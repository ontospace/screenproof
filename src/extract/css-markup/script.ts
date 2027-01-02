// Facts of program code that connect it with the stylesheets.
import type { Expression, Node, SourceFile } from "../../lang/ts"
import type { CssSite } from "../../lang/css/model"
import { tokenizeCss } from "../../lang/css/tokens"
import { lineOf, unwrapExpr, type TsModule } from "../../verify/ast-utils"
import { variableUses } from "../css-rules/model"
import { possibleTexts, readClasses, type ClassReader } from "./classes"
import { words } from "./model"

export interface ModuleUse extends CssSite {
  readonly module: string
  /** Undefined for a key without a finite set of strings. */
  readonly names: readonly string[] | undefined
}

export interface Listener extends CssSite {
  readonly event: string
  /** The selector that finds the element, when the program gives it as a string. */
  readonly selector?: string
  readonly receiver: string
  /** Literal `propertyName` / `animationName` values checked by the listener callback. */
  readonly filters?: readonly string[]
  /** True when the callback inspects `propertyName` / `animationName` in a way that is not a finite literal set. */
  readonly openFilter?: boolean
}

export interface PropertySet extends CssSite {
  readonly name: string
  /** Finite string values assigned to the custom property, when statically known. */
  readonly values?: readonly string[]
}

export interface ScriptFacts {
  readonly modules: ModuleUse[]
  /** Custom properties that the program sets, and that it reads with `getPropertyValue`. */
  readonly sets: PropertySet[]
  readonly reads: (CssSite & { readonly name: string })[]
  /** Calls that set or read a property whose name is not known. */
  readonly openSets: CssSite[]
  readonly openReads: CssSite[]
  /** Classes that the program can add to any element. */
  readonly classes: Set<string>
  readonly open: (CssSite & { readonly reason: string })[]
  /** Text of all string literals outside class attributes. */
  readonly strings: Set<string>
  readonly listeners: Listener[]
  /** The program changes the transition or animation style of an element. */
  readonly motion: CssSite[]
}

export const emptyFacts = (): ScriptFacts => ({
  modules: [],
  sets: [],
  reads: [],
  openSets: [],
  openReads: [],
  classes: new Set(),
  open: [],
  strings: new Set(),
  listeners: [],
  motion: [],
})

const finders = new Set(["querySelector", "querySelectorAll", "getElementById", "closest"])
const inserts = new Set(["insertAdjacentHTML", "setHTMLUnsafe", "setHTML", "write", "writeln", "parseFromString", "createContextualFragment"])

export const readScript = async (
  ts: TsModule,
  source: SourceFile,
  reader: ClassReader,
  place: { readonly file: string; readonly lines: number },
  out: ScriptFacts
): Promise<void> => {
  const at = (node: Node): CssSite => ({ file: place.file, line: lineOf(source, node) + place.lines })
  const texts = async (node: Expression): Promise<readonly string[] | undefined> => {
    const all = (await possibleTexts(reader, node)).map(({ text }) => text)
    return all.some((text) => text.includes("\0")) ? undefined : all
  }
  const recordCssVarReads = async (node: Expression | undefined): Promise<void> => {
    if (node === undefined) return
    const values = await texts(node)
    if (values !== undefined) {
      for (const text of values) {
        if (!text.includes("var(")) continue
        for (const use of variableUses(tokenizeCss(text))) out.reads.push({ ...at(node), name: use.name })
      }
      return
    }
    const inner = unwrapExpr(ts, node)
    if (ts.isTemplateExpression(inner)) {
      const chunks = [inner.head.text, ...inner.templateSpans.map(({ literal }) => literal.text)]
      for (const chunk of chunks) {
        if (!chunk.includes("var(")) continue
        for (const use of variableUses(tokenizeCss(chunk))) out.reads.push({ ...at(node), name: use.name })
      }
    }
  }
  const isInsideStyleAttr = (node: Node): boolean => {
    const parent = node.parent
    if (parent === undefined || !ts.isObjectLiteralExpression(parent)) return false
    let cur: Node = parent
    while (cur.parent !== undefined && (ts.isParenthesizedExpression(cur.parent) || ts.isAsExpression(cur.parent) || ts.isSatisfiesExpression(cur.parent))) cur = cur.parent
    return (
      cur.parent !== undefined &&
      ts.isJsxExpression(cur.parent) &&
      cur.parent.parent !== undefined &&
      ts.isJsxAttribute(cur.parent.parent) &&
      cur.parent.parent.name.getText(source) === "style"
    )
  }
  const property = async (node: Expression | undefined, kind: "sets" | "reads", valueNode?: Expression): Promise<void> => {
    if (node === undefined) return
    const names = await texts(node)
    if (names === undefined) out[kind === "sets" ? "openSets" : "openReads"].push(at(node))
    else {
      const values = kind === "sets" && valueNode !== undefined ? await texts(valueNode) : undefined
      for (const name of names)
        if (name.startsWith("--")) {
          if (kind === "sets") out.sets.push({ ...at(node), name, ...(values === undefined ? {} : { values }) })
          else out.reads.push({ ...at(node), name })
        }
    }
  }
  const readListenerFilters = async (
    handlerInput: Expression | undefined,
    event: string,
    depth = 0
  ): Promise<{ readonly filters: readonly string[]; readonly openFilter: boolean }> => {
    if (handlerInput === undefined || depth > 3) return { filters: [], openFilter: false }
    const field = event === "transitionend" ? "propertyName" : "animationName"
    const handler = unwrapExpr(ts, handlerInput)
    if (ts.isIdentifier(handler) && reader.program !== undefined) {
      const symbol = await reader.program.symbolOf(handler)
      const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
      if (decl !== undefined && ts.isFunctionDeclaration(decl) && decl.body !== undefined) return await scanHandler(decl.parameters[0]?.name, decl.body, field)
      if (decl !== undefined && ts.isVariableDeclaration(decl) && decl.initializer !== undefined) return await readListenerFilters(decl.initializer, event, depth + 1)
      return { filters: [], openFilter: true }
    }
    if (ts.isArrowFunction(handler) || ts.isFunctionExpression(handler)) return await scanHandler(handler.parameters[0]?.name, handler.body, field)
    return { filters: [], openFilter: false }
  }
  const scanHandler = async (param: Node | undefined, body: Node, field: string): Promise<{ readonly filters: readonly string[]; readonly openFilter: boolean }> => {
    let eventName: string | undefined
    let aliasName: string | undefined
    if (param !== undefined && ts.isIdentifier(param)) eventName = param.text
    else if (param !== undefined && ts.isObjectBindingPattern(param)) {
      for (const el of param.elements) {
        const prop = el.propertyName ?? el.name
        if (prop !== undefined && ts.isIdentifier(prop) && prop.text === field && el.name !== undefined && ts.isIdentifier(el.name)) aliasName = el.name.text
      }
    }
    if (eventName === undefined && aliasName === undefined) return { filters: [], openFilter: false }
    const isField = (input: Node): boolean => {
      const node = unwrapExpr(ts, input as Expression)
      if (aliasName !== undefined && ts.isIdentifier(node) && node.text === aliasName) return true
      return eventName !== undefined && ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === eventName && node.name.text === field
    }
    const filters = new Set<string>()
    let openFilter = false
    const recordValues = async (expr: Expression): Promise<void> => {
      const resolved = await texts(expr)
      if (resolved === undefined || resolved.length === 0) openFilter = true
      else for (const item of resolved) filters.add(item)
    }
    const walk = async (node: Node): Promise<void> => {
      if (node !== body && (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node))) return
      if (ts.isBinaryExpression(node)) {
        const op = node.operatorToken.kind
        const isEq =
          op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
          op === ts.SyntaxKind.EqualsEqualsToken ||
          op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
          op === ts.SyntaxKind.ExclamationEqualsToken
        if (isEq && (isField(node.left) || isField(node.right))) {
          await recordValues((isField(node.left) ? node.right : node.left) as Expression)
          return
        }
      }
      if (ts.isSwitchStatement(node) && isField(node.expression)) {
        for (const clause of node.caseBlock.clauses) if (ts.isCaseClause(clause)) await recordValues(clause.expression)
        return
      }
      if (
        ts.isCallExpression(node) &&
        ts.isPropertyAccessExpression(node.expression) &&
        node.expression.name.text === "includes" &&
        node.arguments[0] !== undefined &&
        isField(node.arguments[0])
      ) {
        const arr = unwrapExpr(ts, node.expression.expression)
        if (ts.isArrayLiteralExpression(arr)) {
          for (const el of arr.elements) await recordValues(el as Expression)
          return
        }
        openFilter = true
        return
      }
      if (isField(node) && !(ts.isPropertyAccessExpression(node.parent) && node.parent.name === node)) {
        openFilter = true
        return
      }
      const children: Node[] = []
      ts.forEachChild(node, (child) => {
        children.push(child)
      })
      for (const child of children) await walk(child)
    }
    await walk(body)
    return { filters: [...filters], openFilter }
  }
  const addClasses = async (node: Expression): Promise<void> => {
    const { parts, open } = await readClasses(reader, node)
    for (const { names } of parts) for (const name of names) out.classes.add(name)
    if (open !== undefined) out.open.push({ ...at(node), reason: open })
  }
  /** The selector of the element that `node` names, through constants. */
  const selectorOf = async (input: Expression, depth = 0): Promise<string | undefined> => {
    const node = unwrapExpr(ts, input)
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && finders.has(node.expression.name.text) && node.arguments[0] !== undefined) {
      const names = await texts(node.arguments[0] as Expression)
      if (names?.length !== 1 || node.expression.name.text === "closest") return undefined
      return node.expression.name.text === "getElementById" ? `#${names[0]!}` : names[0]
    }
    if (!ts.isIdentifier(node) || depth > 4) return undefined
    if (reader.program === undefined) return undefined
    const symbol = await reader.program.symbolOf(node)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    if (declaration === undefined || !ts.isVariableDeclaration(declaration) || declaration.initializer === undefined) return undefined
    return ts.isVariableDeclarationList(declaration.parent) && (declaration.parent.flags & ts.NodeFlags.Const) !== 0
      ? await selectorOf(declaration.initializer, depth + 1)
      : undefined
  }

  const visit = async (node: Node): Promise<void> => {
    if (ts.isJsxAttribute(node) && ["className", "class"].includes(node.name.getText(source))) {
      // The markup model reads this value. CSS Modules in it are still uses of their exports.
      await modulesIn(node)
      return
    }
    if (ts.isImportDeclaration(node)) return
    if (ts.isStringLiteralLike(node) || ts.isTemplateHead(node) || ts.isTemplateMiddle(node) || ts.isTemplateTail(node)) out.strings.add(node.text)
    if (ts.isPropertyAssignment(node) && (ts.isStringLiteralLike(node.name) || ts.isComputedPropertyName(node.name))) {
      const values = await texts(node.initializer)
      if (ts.isStringLiteralLike(node.name) && node.name.text.startsWith("--")) out.sets.push({ ...at(node), name: node.name.text, ...(values === undefined ? {} : { values }) })
      if (ts.isComputedPropertyName(node.name)) {
        const names = await texts(node.name.expression)
        for (const name of names ?? []) if (name.startsWith("--")) out.sets.push({ ...at(node), name, ...(values === undefined ? {} : { values }) })
      }
      await recordCssVarReads(node.initializer)
      await visit(node.initializer)
      return
    }
    if (ts.isPropertyAssignment(node) && isInsideStyleAttr(node)) await recordCssVarReads(node.initializer)
    await moduleUse(node)
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)) {
      const { name, expression } = node.expression
      const args = node.arguments as readonly Expression[]
      if (name.text === "setProperty") {
        await property(args[0], "sets", args[1])
        await recordCssVarReads(args[1])
      }
      if (name.text === "getPropertyValue") await property(args[0], "reads")
      if (["add", "toggle", "replace", "remove"].includes(name.text) && ts.isPropertyAccessExpression(expression) && expression.name.text === "classList")
        for (const argument of name.text === "toggle" ? args.slice(0, 1) : name.text === "remove" ? [] : args)
          await addClasses(ts.isSpreadElement(argument) ? argument.expression : argument)
      if (name.text === "setAttribute" && args[0] !== undefined && args[1] !== undefined) {
        const names = await texts(args[0])
        if (names === undefined || names.includes("class")) await addClasses(args[1])
        if (names?.includes("style") === true) {
          out.motion.push(at(node))
          await recordCssVarReads(args[1])
        }
      }
      if (inserts.has(name.text)) out.open.push({ ...at(node), reason: `'${name.text}' can insert markup` })
      if (name.text === "addEventListener" && args[0] !== undefined) {
        for (const event of (await texts(args[0])) ?? [])
          if (event === "transitionend" || event === "animationend") {
            const selector = await selectorOf(expression)
            const { filters, openFilter } = await readListenerFilters(args[1], event)
            out.listeners.push({
              ...at(node),
              event,
              receiver: expression.getText(source),
              ...(selector === undefined ? {} : { selector }),
              ...(filters.length === 0 ? {} : { filters }),
              ...(openFilter ? { openFilter: true } : {}),
            })
          }
      }
    }
    if (ts.isBinaryExpression(node) && ts.isPropertyAccessExpression(node.left) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const name = node.left.name.text
      if (name === "className") await addClasses(node.right)
      if (name === "innerHTML" || name === "outerHTML") out.open.push({ ...at(node), reason: `'${name}' inserts markup` })
      if (name === "cssText" || name.startsWith("transition") || name.startsWith("animation")) out.motion.push(at(node))
      if (name === "cssText" || (ts.isPropertyAccessExpression(node.left.expression) && node.left.expression.name.text === "style")) await recordCssVarReads(node.right)
    }
    const children: Node[] = []
    ts.forEachChild(node, (child) => {
      children.push(child)
    })
    for (const child of children) await visit(child)
  }
  const moduleUse = async (node: Node): Promise<void> => {
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const module = await reader.moduleOf(node.expression)
      if (module !== undefined) out.modules.push({ ...at(node), module, names: ts.isPropertyAccessExpression(node) ? [node.name.text] : await texts(node.argumentExpression) })
    }
  }
  const modulesIn = async (node: Node): Promise<void> => {
    await moduleUse(node)
    const children: Node[] = []
    ts.forEachChild(node, (child) => {
      children.push(child)
    })
    for (const child of children) await modulesIn(child)
  }
  // Named imports of a CSS Module are uses of its exports.
  for (const statement of source.statements) {
    if (!ts.isImportDeclaration(statement)) continue
    const names = statement.importClause?.namedBindings
    if (names === undefined || !ts.isNamedImports(names)) continue
    for (const item of names.elements) {
      const member = await reader.memberOf(item.name)
      const split = member?.lastIndexOf("#") ?? -1
      if (member !== undefined && split >= 0) out.modules.push({ ...at(item), module: member.slice(0, split), names: [member.slice(split + 1)] })
    }
  }
  await visit(source)
}

/** A string of the program names this class, as a word or in a selector. */
export const namesClass = (facts: ScriptFacts, name: string): boolean => [...facts.strings].some((text) => text.includes(`.${name}`) || words(text).includes(name))
