import { everyAsync, mapAsync } from "../../../lang/ts/async"
import { readSmtModel, smtFloat64Bits, smtScalarText, smtString } from "../../smt-output"
import { unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"

export type FinancialFunction =
  | import("../../../lang/ts").FunctionDeclaration
  | import("../../../lang/ts").ArrowFunction
  | import("../../../lang/ts").FunctionExpression
  | import("../../../lang/ts").MethodDeclaration
type Symbol = import("../../../lang/ts").Symbol
type Type = import("../../../lang/ts").Type
type Sort = "number" | "bigint" | "string" | "boolean"
interface Scalar {
  readonly sort: Sort
  readonly term: string
}
interface RecordValue {
  readonly sort: "record"
  readonly fields: ReadonlyMap<string, Value>
  readonly identity?: string
}
export type Value = Scalar | RecordValue
type Env = ReadonlyMap<Symbol, Value>

export const ZERO = "(_ +zero 11 53)"
const NAN = "(_ NaN 11 53)"
const FP64 = "(_ FloatingPoint 11 53)"

export const bitsOf = (n: number): string => {
  const bytes = new DataView(new ArrayBuffer(8))
  bytes.setFloat64(0, n, false)
  return `#x${bytes.getBigUint64(0, false).toString(16).padStart(16, "0")}`
}
const fp = (n: number): string => `((_ to_fp 11 53) ${bitsOf(n)})`
/** Inverse of `jsString`: each UTF-16 unit is one solver character at 0x10000 + unit. */
export const decodeUtf16 = (text: string | undefined): string | undefined => {
  const units = Array.from(text ?? "", (char) => char.codePointAt(0)! - 0x10000)
  return text === undefined || units.some((unit) => unit < 0 || unit > 0xffff) ? undefined : units.map((unit) => String.fromCharCode(unit)).join("")
}

export const jsString = (text: string): string =>
  '"' +
  text
    .split("")
    .map((unit) => `\\u{${(0x10000 + unit.charCodeAt(0)).toString(16)}}`)
    .join("") +
  '"'

const same = (value: Value, other: Value, structural: boolean): string | undefined => {
  if (value.sort !== other.sort) return "false"
  if (value.sort === "record") {
    if (other.sort !== "record") return "false"
    if (!structural) return value.identity !== undefined && value.identity === other.identity ? "true" : undefined
    if (value.fields.size !== other.fields.size) return "false"
    const terms: string[] = []
    for (const [key, field] of value.fields) {
      const peer = other.fields.get(key)
      if (!peer) return "false"
      const comparison = same(field, peer, true)
      if (!comparison) return undefined
      terms.push(comparison)
    }
    return terms.length === 0 ? "true" : `(and ${terms.join(" ")})`
  }
  if (other.sort === "record") return "false"
  return `(${value.sort === "number" && !structural ? "fp.eq" : "="} ${value.term} ${other.term})`
}

export const dataEquals = (left: Value, right: Value): string | undefined => same(left, right, true)
const scalar = (sort: Sort, term: string): Scalar => ({ sort, term })
const choose = (condition: string, yes: Value, no: Value): Value | undefined => {
  if (yes.sort !== no.sort) return undefined
  if (yes.sort !== "record") {
    if (no.sort === "record") return undefined
    return scalar(yes.sort, yes.term === no.term ? yes.term : `(ite ${condition} ${yes.term} ${no.term})`)
  }
  if (no.sort !== "record" || yes.fields.size !== no.fields.size) return undefined
  const fields = new Map<string, Value>()
  for (const [key, value] of yes.fields) {
    const other = no.fields.get(key)
    const resolved = other && choose(condition, value, other)
    if (!resolved) return undefined
    fields.set(key, resolved)
  }
  return { sort: "record", fields }
}
const truth = (value: Value): string => {
  if (value.sort === "record") return "true"
  if (value.sort === "number") return `(and (not (fp.isNaN ${value.term})) (not (fp.isZero ${value.term})))`
  if (value.sort === "bigint") return `(not (= ${value.term} 0))`
  if (value.sort === "string") return `(not (= ${value.term} ""))`
  return value.term
}

const fpExtrema = (fn: "max" | "min"): string => {
  const zero = fn === "max" ? `(ite (or (= a ${ZERO}) (= b ${ZERO})) ${ZERO} (_ -zero 11 53))` : `(ite (or (= a (_ -zero 11 53)) (= b (_ -zero 11 53))) (_ -zero 11 53) ${ZERO})`
  return `(define-fun js_${fn} ((a ${FP64}) (b ${FP64})) ${FP64} (ite (or (fp.isNaN a) (fp.isNaN b)) ${NAN} (ite (and (fp.isZero a) (fp.isZero b)) ${zero} (fp.${fn} a b))))`
}
const NUMBER_DECLS = [
  fpExtrema("max"),
  fpExtrema("min"),
  `(define-fun js_round ((n ${FP64})) ${FP64} (let ((floor (fp.roundToIntegral RTN n)))
     (let ((r (ite (fp.geq (fp.sub RNE n floor) ${fp(0.5)}) (fp.add RNE floor ${fp(1)}) floor)))
       (ite (and (fp.isZero r) (fp.isNegative n)) (_ -zero 11 53) r))))`,
]

export const knownGlobal = async (prog: DataflowProgram, n: import("../../../lang/ts").Identifier, name: string): Promise<boolean> => {
  if (n.text !== name) return false
  return !((await prog.symbolOf(n))?.declarations ?? []).some((d) => d.getSourceFile() === n.getSourceFile())
}

export const createFinancialModel = (prog: DataflowProgram) => {
  const { ts, checker } = prog
  const inputs = new Map<string, { readonly sort: Sort; readonly label: string }>()
  const usedNumbers = new Set<string>()
  const declarations = (): string[] => [
    ...NUMBER_DECLS.filter((decl) => [...usedNumbers].some((op) => decl.startsWith(`(define-fun js_${op} `))),
    ...[...inputs].flatMap(([id, input]) => {
      if (input.sort === "number") return [`(declare-const ${id} (_ BitVec 64))`]
      if (input.sort === "string") return [`(declare-const ${id} String)`, `(assert (str.in_re ${id} (re.* (re.range "\\u{10000}" "\\u{1ffff}"))))`]
      return [`(declare-const ${id} ${input.sort === "bigint" ? "Int" : "Bool"})`]
    }),
  ]
  const modelText = (raw: string | undefined): string | undefined => {
    const model = readSmtModel(raw)
    if (model === undefined) return undefined
    const decoded: string[] = []
    for (const [id, { sort, label }] of inputs) {
      const term = model.get(id)?.value
      const text = sort === "string" ? decodeUtf16(smtString(term)) : undefined
      const number = sort === "number" ? smtFloat64Bits(term) : undefined
      const data = sort === "string" ? text && JSON.stringify(text) : sort === "number" ? number : smtScalarText(term)
      if (sort === "string" && text === "") decoded.push(`${label}=""`)
      else if (data !== undefined) decoded.push(`${label}=${Object.is(data, -0) ? "-0" : data}`)
    }
    return decoded.join(", ") || undefined
  }
  const input = async (key: string, label: string, type: Type, depth = 0): Promise<Value | undefined> => {
    if (depth > 3) return undefined
    const mask = type.flags
    const sort: Sort | undefined =
      mask & ts.TypeFlags.NumberLike
        ? "number"
        : mask & ts.TypeFlags.BigIntLike
          ? "bigint"
          : mask & ts.TypeFlags.StringLike
            ? "string"
            : ts.TypeFlags.BooleanLike & mask || (type.isUnion() && type.types.every((t) => (t.flags & ts.TypeFlags.BooleanLike) !== 0))
              ? "boolean"
              : undefined
    if (sort !== undefined) {
      const id = `input_${key}`
      inputs.set(id, { sort, label })
      return scalar(sort, sort === "number" ? `((_ to_fp 11 53) ${id})` : id)
    }
    if (!(mask & ts.TypeFlags.Object) || (await checker.getIndexInfosOfType(type)).length > 0 || (await type.getCallSignatures()).length > 0) return undefined
    const fields = new Map<string, Value>()
    for (const [i, field] of (await checker.getPropertiesOfType(type)).entries()) {
      const decl = field.valueDeclaration ?? field.declarations?.[0]
      if (!decl || !ts.isPropertySignature(decl) || (field.flags & ts.SymbolFlags.Optional) !== 0) return undefined
      const fieldValue = await input(`${key}_${i}`, `${label}.${field.name}`, await checker.getTypeOfSymbolAtLocation(field, decl), depth + 1)
      if (!fieldValue) return undefined
      fields.set(field.name, fieldValue)
    }
    return fields.size > 0 ? { sort: "record", fields, identity: key } : undefined
  }

  const bind = async (n: import("../../../lang/ts").BindingName, value: Value, env: Map<Symbol, Value>): Promise<boolean> => {
    if (ts.isIdentifier(n)) {
      const key = await prog.symbolOf(n)
      if (!key) return false
      env.set(key, value)
      return true
    }
    if (!ts.isObjectBindingPattern(n) || value.sort !== "record") return false
    return await everyAsync(n.elements, async (el) => {
      if (el.dotDotDotToken || el.initializer) return false
      const name = el.propertyName ?? el.name!
      if (!ts.isIdentifier(name) && !ts.isStringLiteral(name)) return false
      const field = value.fields.get(name.text)
      return field !== undefined && (await bind(el.name!, field, env))
    })
  }

  const params = async (fn: FinancialFunction): Promise<Value[] | undefined> => {
    const values: Value[] = []
    for (const [i, p] of fn.parameters.entries()) {
      if (p.dotDotDotToken || p.questionToken || p.initializer) return undefined
      const val = await input(`${fn.pos}_${i}`, p.name.getText(), await checker.getTypeAtLocation(p))
      if (!val) return undefined
      values.push(val)
    }
    return values
  }

  const lexical = async (expr: import("../../../lang/ts").Identifier, env: Env, depth: number): Promise<Value | undefined> => {
    const symbol = await prog.symbolOf(expr)
    if (symbol && env.has(symbol)) return env.get(symbol)
    const dec = symbol?.valueDeclaration
    if (dec && ts.isVariableDeclaration(dec) && dec.initializer && dec.getEnd() <= expr.getStart() && (dec.parent.flags & ts.NodeFlags.Const) !== 0)
      return await lower(dec.initializer, env, depth + 1)
    if (dec && ts.isParameter(dec) && ts.isIdentifier(dec.name) && !dec.questionToken && !dec.initializer && !dec.dotDotDotToken) {
      const decl = dec.parent
      return await input(`${decl.pos}_${decl.parameters.indexOf(dec)}`, dec.name.text, await checker.getTypeAtLocation(dec))
    }
    if (dec && ts.isBindingElement(dec) && ts.isObjectBindingPattern(dec.parent) && ts.isParameter(dec.parent.parent)) {
      const p = dec.parent.parent
      const record =
        !p.initializer && !p.dotDotDotToken ? await input(`${p.parent.pos}_${p.parent.parameters.indexOf(p)}`, p.name.getText(), await checker.getTypeAtLocation(p)) : undefined
      const key = dec.propertyName ?? dec.name!
      if (record && record.sort === "record" && !dec.initializer && !dec.dotDotDotToken && ts.isIdentifier(key)) return record.fields.get(key.text)
    }
    if (await knownGlobal(prog, expr, "NaN")) return scalar("number", NAN)
    if (await knownGlobal(prog, expr, "Infinity")) return scalar("number", "(_ +oo 11 53)")
    return undefined
  }

  const binary = async (expr: import("../../../lang/ts").BinaryExpression, env: Env, depth: number): Promise<Value | undefined> => {
    const left = await lower(expr.left, env, depth + 1)
    const right = await lower(expr.right, env, depth + 1)
    if (!left || !right) return undefined
    const op = expr.operatorToken.getText()
    if (op === "===" || op === "!==") {
      const eq = same(left, right, false)
      return eq !== undefined ? scalar("boolean", op === "===" ? eq : `(not ${eq})`) : undefined
    }
    if (op === "&&" || op === "||") return op === "&&" ? choose(truth(left), right, left) : choose(truth(left), left, right)
    if (left.sort !== right.sort || left.sort === "record" || right.sort === "record") return undefined
    const [a, b] = [left.term, right.term]
    const arithmetic: Readonly<Record<string, string>> = { "+": "add", "-": "sub", "*": "mul", "/": "div" }
    const comparison: Readonly<Record<string, string>> = { "<": "lt", "<=": "leq", ">": "gt", ">=": "geq" }
    if (left.sort === "number" && Object.hasOwn(arithmetic, op)) return scalar("number", `(fp.${arithmetic[op]} RNE ${a} ${b})`)
    if (left.sort === "number" && Object.hasOwn(comparison, op)) return scalar("boolean", `(fp.${comparison[op]} ${a} ${b})`)
    if (left.sort === "bigint" && ["+", "-", "*"].includes(op)) return scalar("bigint", `(${op} ${a} ${b})`)
    if (left.sort === "bigint" && Object.hasOwn(comparison, op)) return scalar("boolean", `(${op} ${a} ${b})`)
    if (left.sort === "string" && op === "+") return scalar("string", `(str.++ ${a} ${b})`)
    if (left.sort === "string" && Object.hasOwn(comparison, op)) return scalar("boolean", `(str.${op.length === 1 ? "<" : "<="} ${op.startsWith(">") ? `${b} ${a}` : `${a} ${b}`})`)
    return undefined
  }

  const lower = async (raw: TsExpression, env: Env = new Map(), depth = 0): Promise<Value | undefined> => {
    if (depth > 64) return undefined
    const expr = unwrapExpr(ts, raw)
    if (ts.isNumericLiteral(expr)) return scalar("number", fp(Number(expr.text)))
    if (ts.isBigIntLiteral(expr)) return scalar("bigint", BigInt(expr.text.slice(0, -1)).toString())
    if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return scalar("string", jsString(expr.text))
    if (expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword) return scalar("boolean", expr.kind === ts.SyntaxKind.TrueKeyword ? "true" : "false")
    if (ts.isIdentifier(expr)) return await lexical(expr, env, depth)
    if (ts.isBinaryExpression(expr)) return await binary(expr, env, depth)
    if (ts.isPrefixUnaryExpression(expr)) {
      const operand = await lower(expr.operand, env, depth + 1)
      if (!operand) return undefined
      if (expr.operator === ts.SyntaxKind.ExclamationToken) return scalar("boolean", `(not ${truth(operand)})`)
      if (expr.operator === ts.SyntaxKind.MinusToken && operand.sort === "number") return scalar("number", `(fp.neg ${operand.term})`)
      if (expr.operator === ts.SyntaxKind.MinusToken && operand.sort === "bigint") return scalar("bigint", `(- ${operand.term})`)
    }
    if (ts.isConditionalExpression(expr)) {
      const condition = await lower(expr.condition, env, depth + 1)
      const yes = await lower(expr.whenTrue, env, depth + 1)
      const no = await lower(expr.whenFalse, env, depth + 1)
      return condition && yes && no ? choose(truth(condition), yes, no) : undefined
    }
    if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
      const object = await lower(expr.expression, env, depth + 1)
      const key = ts.isPropertyAccessExpression(expr) ? expr.name.text : ts.isStringLiteral(expr.argumentExpression) ? expr.argumentExpression.text : undefined
      return object?.sort === "record" && key !== undefined ? object.fields.get(key) : undefined
    }
    if (ts.isObjectLiteralExpression(expr)) {
      const fields = new Map<string, Value>()
      for (const property of expr.properties) {
        if (ts.isSpreadAssignment(property)) {
          const spread = await lower(property.expression, env, depth + 1)
          if (spread?.sort !== "record") return undefined
          for (const [key, value] of spread.fields) fields.set(key, value)
          continue
        }
        if (!ts.isPropertyAssignment(property) && !ts.isShorthandPropertyAssignment(property)) return undefined
        const key = property.name
        if ((!ts.isIdentifier(key) && !ts.isStringLiteral(key)) || key.text === "__proto__") return undefined
        const value = ts.isShorthandPropertyAssignment(property) ? await shorthand(property, env, depth) : await lower(property.initializer, env, depth + 1)
        if (!value) return undefined
        fields.set(key.text, value)
      }
      return { sort: "record", fields }
    }
    if (
      ts.isCallExpression(expr) &&
      ts.isPropertyAccessExpression(expr.expression) &&
      ts.isIdentifier(expr.expression.expression) &&
      (await knownGlobal(prog, expr.expression.expression, "Math"))
    ) {
      const method = expr.expression.name.text
      const values = await mapAsync(expr.arguments, async (arg) => await lower(arg, env, depth + 1))
      if (!values.every((val): val is Scalar & { sort: "number" } => val?.sort === "number")) return undefined
      if (method === "max" || method === "min") {
        usedNumbers.add(method)
        const base = method === "max" ? "(_ -oo 11 53)" : "(_ +oo 11 53)"
        if (values.length === 0) return scalar("number", base)
        return scalar(
          "number",
          values
            .map((val) => val.term)
            .sort()
            .reduce((a, b) => `(js_${method} ${a} ${b})`)
        )
      }
      const value = values[0]
      if (!value || values.length !== 1) return undefined
      if (method === "round") {
        usedNumbers.add(method)
        return scalar("number", `(js_round ${value.term})`)
      }
      if (["floor", "ceil", "trunc"].includes(method))
        return scalar("number", `(fp.roundToIntegral ${method === "floor" ? "RTN" : method === "ceil" ? "RTP" : "RTZ"} ${value.term})`)
      if (method === "abs") return scalar("number", `(fp.abs ${value.term})`)
    }
    return undefined
  }

  const shorthand = async (p: import("../../../lang/ts").ShorthandPropertyAssignment, env: Env, depth = 0): Promise<Value | undefined> => {
    const key = await checker.getShorthandAssignmentValueSymbol(p)
    if (!key) return undefined
    const value = env.get(key)
    if (value) return value
    const dec = key.valueDeclaration
    if (dec && ts.isVariableDeclaration(dec) && dec.initializer && (dec.parent.flags & ts.NodeFlags.Const) !== 0) return await lower(dec.initializer, env, depth + 1)
    if (dec && ts.isParameter(dec) && ts.isIdentifier(dec.name)) return await lexical(dec.name, env, depth)
    return undefined
  }

  const fnValue = async (fn: FinancialFunction, args: readonly Value[]): Promise<Value | undefined> => {
    if (
      !fn.body ||
      args.length !== fn.parameters.length ||
      ("asteriskToken" in fn && fn.asteriskToken !== undefined) ||
      ts.getModifiers(fn)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
    )
      return undefined
    const env = new Map<Symbol, Value>()
    if (!(await everyAsync(fn.parameters, async (p, i) => await bind(p.name, args[i]!, env)))) return undefined
    if (!ts.isBlock(fn.body)) return await lower(fn.body, env)
    let fuel = 256
    const exec = async (stmts: readonly import("../../../lang/ts").Statement[], state: Env): Promise<Value | undefined> => {
      if (--fuel <= 0) return undefined
      const [stmt, ...rest] = stmts
      if (!stmt) return undefined
      if (ts.isReturnStatement(stmt)) return stmt.expression ? await lower(stmt.expression, state) : undefined
      if (ts.isBlock(stmt)) return await exec([...stmt.statements, ...rest], state)
      if (ts.isIfStatement(stmt)) {
        const condition = await lower(stmt.expression, state)
        if (!condition) return undefined
        const guard = truth(condition)
        if (guard === "true") return await exec([stmt.thenStatement, ...rest], state)
        const yes = guard === "false" ? undefined : await exec([stmt.thenStatement, ...rest], state)
        const no = await exec(stmt.elseStatement ? [stmt.elseStatement, ...rest] : rest, state)
        return guard === "false" ? no : yes && no ? choose(guard, yes, no) : undefined
      }
      if (ts.isVariableStatement(stmt)) {
        const local = new Map(state)
        for (const d of stmt.declarationList.declarations) {
          const value = d.initializer && (await lower(d.initializer, local))
          if (!value || !(await bind(d.name, value, local))) return undefined
        }
        return await exec(rest, local)
      }
      if (
        ts.isExpressionStatement(stmt) &&
        ts.isBinaryExpression(stmt.expression) &&
        stmt.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isIdentifier(stmt.expression.left)
      ) {
        const target = await prog.symbolOf(stmt.expression.left)
        const value = await lower(stmt.expression.right, state)
        if (!target || !state.has(target) || !value) return undefined
        return await exec(rest, new Map([...state, [target, value]]))
      }
      if (ts.isEmptyStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isFunctionDeclaration(stmt)) return await exec(rest, state)
      return undefined
    }
    return await exec(fn.body.statements, env)
  }
  const numericSamples = (): string[] =>
    [...inputs].flatMap(([id, info]) =>
      info.sort === "number"
        ? [`(or ${[-100, -1, -0, 0, 0.1, 0.2, 0.5, 1, 10, 100, 1000, Number.MAX_SAFE_INTEGER, Number.MAX_VALUE].map((n) => `(= ${id} ${bitsOf(n)})`).join(" ")})`]
        : []
    )
  return { lower, shorthand, fnValue, params, declarations, modelText, numericSamples, hasInput: () => inputs.size > 0 }
}

export const owningFunction = (prog: DataflowProgram, n: TsNode): import("../../../lang/ts").FunctionLikeDeclaration | undefined => {
  for (let p = n.parent; p !== undefined; p = p.parent) if (prog.ts.isFunctionLike(p)) return p as import("../../../lang/ts").FunctionLikeDeclaration
  return undefined
}
