// The classes of a class expression. The type checker and constant bindings give the finite values.
import type { Expression, FunctionLikeDeclaration, Node } from "../../lang/ts"
import { unwrapExpr, type TsModule } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { allOf, always, mergeClasses, words, type ClassPart, type ClassValue, type Cond } from "./model"

const joiners = new Set(["clsx", "clsx/lite", "classnames", "classcat", "tailwind-merge"])
const gap = "\0"
const limit = 64

interface Text {
  readonly when: Cond
  /** A gap character stands for text that is not known. */
  readonly text: string
}

export interface ClassReader {
  readonly ts: TsModule
  /** Absent for a template expression, which has no types. */
  readonly program?: DataflowProgram
  /** Names of conditions are equal only inside one scope. */
  readonly scope: string
  /** The CSS Module file that an expression names. */
  readonly moduleOf: (node: Expression) => Promise<string | undefined>
  /** The `file#name` of a named import from a CSS Module. */
  readonly memberOf: (node: Expression) => Promise<string | undefined>
}

const truthyText = (reader: ClassReader, node: Expression): string => `${reader.scope} ${node.getText().replace(/\s+/g, " ")}`

/** A condition with the names of its inputs. */
export const readCondition = (reader: ClassReader, input: Expression): Cond => {
  const { ts } = reader
  const node = unwrapExpr(ts, input)
  if (node.kind === ts.SyntaxKind.TrueKeyword) return always
  if (node.kind === ts.SyntaxKind.FalseKeyword) return { kind: "not", of: always }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) return { kind: "not", of: readCondition(reader, node.operand) }
  if (ts.isBinaryExpression(node)) {
    const { kind } = node.operatorToken
    if (kind === ts.SyntaxKind.AmpersandAmpersandToken) return { kind: "and", of: [readCondition(reader, node.left), readCondition(reader, node.right)] }
    if (kind === ts.SyntaxKind.BarBarToken) return { kind: "or", of: [readCondition(reader, node.left), readCondition(reader, node.right)] }
    const equal = kind === ts.SyntaxKind.EqualsEqualsEqualsToken || kind === ts.SyntaxKind.EqualsEqualsToken
    const unequal = kind === ts.SyntaxKind.ExclamationEqualsEqualsToken || kind === ts.SyntaxKind.ExclamationEqualsToken
    const [subject, value] = ts.isStringLiteralLike(node.right) ? [node.left, node.right.text] : ts.isStringLiteralLike(node.left) ? [node.right, node.left.text] : []
    if ((equal || unequal) && subject !== undefined && value !== undefined) {
      const test: Cond = { kind: "equals", name: truthyText(reader, subject), value }
      return equal ? test : { kind: "not", of: test }
    }
  }
  // Two calls with the same text can return different values.
  let calls = false
  const visit = (child: Node): void => {
    calls ||= ts.isCallExpression(child)
    child.forEachChild(visit)
  }
  visit(node)
  return { kind: "atom", name: calls ? `${truthyText(reader, node)} at ${node.pos}` : truthyText(reader, node) }
}

/** The initializer of a constant, or the declaration of an import. */
const declarationOf = async (reader: ClassReader, node: Expression): Promise<Node | undefined> => {
  const symbol = await reader.program?.symbolOf(node)
  return symbol?.valueDeclaration ?? symbol?.declarations?.[0]
}

const constant = async (reader: ClassReader, node: Expression): Promise<Expression | undefined> => {
  const { ts } = reader
  if (!ts.isIdentifier(node)) return undefined
  const declaration = await declarationOf(reader, node)
  if (declaration === undefined || !ts.isVariableDeclaration(declaration) || declaration.initializer === undefined || !ts.isIdentifier(declaration.name)) return undefined
  return ts.isVariableDeclarationList(declaration.parent) && (declaration.parent.flags & ts.NodeFlags.Const) !== 0 ? declaration.initializer : undefined
}

/** The package that an identifier comes from. */
export const importedFrom = async (reader: ClassReader, node: Expression): Promise<string | undefined> => {
  const { ts, program } = reader
  if (program === undefined || !ts.isIdentifier(node)) return undefined
  const own = await program.checker.getSymbolAtLocation(node)
  for (let cursor: Node | undefined = own?.declarations?.[0]; cursor !== undefined; cursor = cursor.parent)
    if (ts.isImportDeclaration(cursor)) return ts.isStringLiteralLike(cursor.moduleSpecifier) ? cursor.moduleSpecifier.text : undefined
  return undefined
}

/** `cn(...inputs)` that only passes its inputs to class joiners. */
const passesInputs = async (reader: ClassReader, fn: FunctionLikeDeclaration): Promise<boolean> => {
  const { ts } = reader
  const [input] = fn.parameters
  if (fn.parameters.length !== 1 || input?.dotDotDotToken === undefined || !ts.isIdentifier(input.name) || fn.body === undefined) return false
  const [only] = ts.isBlock(fn.body) ? fn.body.statements : []
  let value: Expression | undefined = ts.isBlock(fn.body)
    ? fn.body.statements.length === 1 && only !== undefined && ts.isReturnStatement(only)
      ? only.expression
      : undefined
    : (fn.body as Expression)
  while (value !== undefined) {
    const call = unwrapExpr(ts, value)
    if (!ts.isCallExpression(call) || call.arguments.length !== 1 || !joiners.has((await importedFrom(reader, call.expression)) ?? "")) return false
    const argument = call.arguments[0]!
    const inner = ts.isSpreadElement(argument) ? argument.expression : argument
    if (ts.isIdentifier(inner)) return inner.text === input.name.text
    value = inner as Expression
  }
  return false
}

const isJoiner = async (reader: ClassReader, callee: Expression, call: import("../../lang/ts").CallExpression): Promise<boolean> => {
  const from = await importedFrom(reader, callee)
  if (from !== undefined && joiners.has(from)) return true
  const fn = await reader.program?.resolveCalleeDecl(call)
  return fn !== undefined && (await passesInputs(reader, fn))
}

const cross = (left: readonly Text[], right: readonly Text[]): readonly Text[] => {
  const out = left.flatMap((a) => right.map((b) => ({ when: allOf([a.when, b.when]), text: a.text + b.text })))
  return out.length > limit ? [{ when: always, text: ` ${gap} ` }] : out
}

const unknownText: readonly Text[] = [{ when: always, text: gap }]

/** Every string that an expression can produce, with its condition. */
export const possibleTexts = async (reader: ClassReader, input: Expression, depth = 0): Promise<readonly Text[]> => {
  const { ts, program } = reader
  const node = unwrapExpr(ts, input)
  const next = async (child: Expression): Promise<readonly Text[]> => await possibleTexts(reader, child, depth + 1)
  if (depth > 12) return unknownText
  if (ts.isStringLiteralLike(node) || ts.isNumericLiteral(node)) return [{ when: always, text: node.text }]
  if (node.kind === ts.SyntaxKind.NullKeyword || node.kind === ts.SyntaxKind.FalseKeyword || (ts.isIdentifier(node) && node.text === "undefined"))
    return [{ when: always, text: "" }]
  const guarded = (when: Cond, texts: readonly Text[]): readonly Text[] => texts.map((item) => ({ when: allOf([when, item.when]), text: item.text }))
  if (ts.isConditionalExpression(node)) {
    const when = readCondition(reader, node.condition)
    return [...guarded(when, await next(node.whenTrue)), ...guarded({ kind: "not", of: when }, await next(node.whenFalse))]
  }
  if (ts.isBinaryExpression(node)) {
    const { kind } = node.operatorToken
    const when = readCondition(reader, node.left)
    if (kind === ts.SyntaxKind.AmpersandAmpersandToken) return [...guarded(when, await next(node.right)), { when: { kind: "not", of: when }, text: "" }]
    if (kind === ts.SyntaxKind.BarBarToken || kind === ts.SyntaxKind.QuestionQuestionToken)
      return [...guarded(when, await next(node.left)), ...guarded({ kind: "not", of: when }, await next(node.right))]
    if (kind === ts.SyntaxKind.PlusToken) return cross(await next(node.left), await next(node.right))
  }
  if (ts.isTemplateExpression(node)) {
    let texts: readonly Text[] = [{ when: always, text: node.head.text }]
    for (const span of node.templateSpans) texts = cross(cross(texts, await next(span.expression)), [{ when: always, text: span.literal.text }])
    return texts
  }
  if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    const keys = ts.isPropertyAccessExpression(node) ? [{ when: always, text: node.name.text }] : await next(node.argumentExpression)
    const module = await reader.moduleOf(node.expression)
    if (module !== undefined) return keys.map(({ when, text }) => ({ when, text: text.includes(gap) ? gap : `${module}#${text}` }))
    const table = await constant(reader, node.expression)
    const object = table === undefined ? undefined : unwrapExpr(ts, table)
    if (object !== undefined && ts.isObjectLiteralExpression(object)) {
      const entries = object.properties.map((item) =>
        ts.isPropertyAssignment(item) && (ts.isIdentifier(item.name) || ts.isStringLiteralLike(item.name)) ? { key: item.name.text, value: item.initializer } : undefined
      )
      if (entries.every((entry) => entry !== undefined)) {
        const known = keys.some(({ text }) => text.includes(gap))
          ? // The key is not known, so each entry is possible.
            entries.map(({ key }) => ({ when: { kind: "equals", name: truthyText(reader, node), value: key } as Cond, text: key }))
          : keys
        const out: Text[] = []
        for (const { when, text } of known) {
          const entry = entries.find(({ key }) => key === text)
          if (entry !== undefined) out.push(...guarded(when, await next(entry.value)))
        }
        return out.length > limit ? unknownText : out
      }
    }
  }
  if (program === undefined) return unknownText
  const member = await reader.memberOf(node)
  if (member !== undefined) return [{ when: always, text: member }]
  const value = await constant(reader, node)
  if (value !== undefined) return await next(value)
  const type = await program.checker.getTypeAtLocation(node)
  const members = type.isUnion() ? type.types : [type]
  const empty = ts.TypeFlags.Undefined | ts.TypeFlags.Null | ts.TypeFlags.BooleanLiteral
  const texts = members.map((member) => (member.isStringLiteral() ? member.value : (member.flags & empty) !== 0 ? "" : undefined))
  if (texts.length === 0 || texts.some((text) => text === undefined)) return unknownText
  const domain = [...new Set(texts as readonly string[])]
  return domain.map((text) => ({ when: domain.length === 1 ? always : { kind: "equals", name: truthyText(reader, node), value: text, domain }, text }))
}

/** A property or parameter that carries the classes of the users of this component. */
const isForwarded = async (reader: ClassReader, node: Expression): Promise<boolean> => {
  const { ts } = reader
  const names = new Set(["className", "class"])
  if (ts.isPropertyAccessExpression(node)) {
    const owner = await declarationOf(reader, node.expression)
    return names.has(node.name.text) && owner !== undefined && ts.isParameter(owner)
  }
  if (!ts.isIdentifier(node)) return false
  const declaration = await declarationOf(reader, node)
  if (declaration === undefined || !ts.isBindingElement(declaration)) return false
  const key = declaration.propertyName ?? declaration.name
  return ts.isIdentifier(key) && names.has(key.text) && declaration.parent.parent !== undefined && ts.isParameter(declaration.parent.parent)
}

const ofTexts = (texts: readonly Text[], reason: string): ClassValue => {
  const parts: ClassPart[] = texts.map(({ when, text }) => ({ when, names: words(text).filter((word) => !word.includes(gap)) })).filter(({ names }) => names.length > 0)
  return { parts, ...(texts.some(({ text }) => text.includes(gap)) ? { open: reason } : {}) }
}

/** The classes of an expression for a class attribute, or for an argument of a class joiner. */
export const readClasses = async (reader: ClassReader, input: Expression, depth = 0): Promise<ClassValue> => {
  const { ts } = reader
  const node = unwrapExpr(ts, input)
  const under = (when: Cond, value: ClassValue): ClassValue => ({ ...value, parts: value.parts.map((part) => ({ when: allOf([when, part.when]), names: part.names })) })
  const next = async (child: Expression): Promise<ClassValue> => await readClasses(reader, child, depth + 1)
  const reason = `the expression '${node.getText().replace(/\s+/g, " ").slice(0, 60)}' has no finite set of strings`
  if (depth > 12) return { parts: [], open: reason }
  if (await isForwarded(reader, node)) return { parts: [], forwards: true }
  if (ts.isArrayLiteralExpression(node)) {
    const values: ClassValue[] = []
    for (const item of node.elements) values.push(ts.isSpreadElement(item) ? { parts: [], open: reason } : await next(item as Expression))
    return mergeClasses(values)
  }
  if (ts.isObjectLiteralExpression(node)) {
    const values: ClassValue[] = []
    for (const item of node.properties) {
      const name = ts.isPropertyAssignment(item) || ts.isShorthandPropertyAssignment(item) ? item.name : undefined
      if (name === undefined) return { parts: [], open: reason }
      const key = ts.isComputedPropertyName(name) ? ofTexts(await possibleTexts(reader, name.expression), reason) : ofTexts([{ when: always, text: name.text }], reason)
      values.push(under(readCondition(reader, ts.isPropertyAssignment(item) ? item.initializer : (name as Expression)), key))
    }
    return mergeClasses(values)
  }
  if (ts.isCallExpression(node)) {
    if (await isJoiner(reader, node.expression, node)) {
      const values: ClassValue[] = []
      for (const item of node.arguments) values.push(ts.isSpreadElement(item) ? { parts: [], open: reason } : await next(item as Expression))
      return mergeClasses(values)
    }
    // `[a, b].filter(Boolean).join(" ")`
    const callee = node.expression
    const separator = node.arguments[0]
    if (
      ts.isPropertyAccessExpression(callee) &&
      callee.name.text === "join" &&
      separator !== undefined &&
      ts.isStringLiteralLike(separator) &&
      separator.text.trim() === "" &&
      separator.text !== ""
    ) {
      const list = unwrapExpr(ts, callee.expression)
      const filtered =
        ts.isCallExpression(list) && ts.isPropertyAccessExpression(list.expression) && list.expression.name.text === "filter" && list.arguments[0]?.getText() === "Boolean"
          ? unwrapExpr(ts, list.expression.expression)
          : list
      if (ts.isArrayLiteralExpression(filtered)) return await next(filtered)
    }
  }
  if (ts.isConditionalExpression(node)) {
    const when = readCondition(reader, node.condition)
    return mergeClasses([under(when, await next(node.whenTrue)), under({ kind: "not", of: when }, await next(node.whenFalse))])
  }
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return under(readCondition(reader, node.left), await next(node.right))
  if (ts.isBinaryExpression(node) && (node.operatorToken.kind === ts.SyntaxKind.BarBarToken || node.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)) {
    const when = readCondition(reader, node.left)
    return mergeClasses([under(when, await next(node.left)), under({ kind: "not", of: when }, await next(node.right))])
  }
  if (ts.isTemplateExpression(node)) {
    // A reference between spaces is a complete list of classes.
    const values: ClassValue[] = []
    const spans = node.templateSpans
    const separate = spans.every((span, index) => {
      const before = index === 0 ? node.head.text : spans[index - 1]!.literal.text
      return (before === "" ? index === 0 : /\s$/.test(before)) && (span.literal.text === "" ? index === spans.length - 1 : /^\s/.test(span.literal.text))
    })
    if (separate) {
      values.push(ofTexts([{ when: always, text: [node.head.text, ...spans.map(({ literal }) => literal.text)].join(" ") }], reason))
      for (const span of spans) values.push(await next(span.expression))
      return mergeClasses(values)
    }
  }
  const value = await constant(reader, node)
  if (value !== undefined) return await next(value)
  return ofTexts(await possibleTexts(reader, node), reason)
}
