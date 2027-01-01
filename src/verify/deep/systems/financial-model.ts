import { decodeFloat64Smt } from "../../ts-dafny/fp-numeric"
import { unwrapExpr, type TsExpression, type TsNode } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"

export type FinancialFunction =
  | import("typescript").FunctionDeclaration
  | import("typescript").ArrowFunction
  | import("typescript").FunctionExpression
  | import("typescript").MethodDeclaration
type Symbol = import("typescript").Symbol
type Type = import("typescript").Type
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

export const knownGlobal = (prog: DataflowProgram, n: import("typescript").Identifier, name: string): boolean => {
  if (n.text !== name) return false
  return !(prog.symbolOf(n)?.declarations ?? []).some((d) => d.getSourceFile() === n.getSourceFile())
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
    if (!raw) return undefined
    const decoded: string[] = []
    for (const [id, value] of inputs) {
      const ref = new RegExp(
        `\\(define-fun\\s+${id}\\s+\\(\\)\\s+(?:\\(_ BitVec 64\\)|Bool|Int|String)\\s+("(?:[^"]|"")*"|#x[0-9a-fA-F]{16}|#b[01]{64}|\\(_\\s+bv\\d+\\s+64\\)|\\(- \\d+\\)|[^\\s()]+)`
      ).exec(raw)?.[1]
      if (ref === undefined) continue
      // A shared Z3 process may print a 64-bit value as decimal rather
      // than hex. Decode the bit pattern without rounding it via Number.
      const data =
        value.sort === "number"
          ? decodeFloat64Smt("((_ to_fp 11 53) " + ref + ")")
          : ref.startsWith('"')
            ? JSON.stringify(
                Array.from(ref.slice(1, -1).replace(/\\u\{([0-9a-fA-F]+)\}/g, (_, code: string) => String.fromCodePoint(Number.parseInt(code, 16))))
                  .map((cp) => String.fromCharCode(cp.codePointAt(0)! - 0x10000))
                  .join("")
              )
            : ref.replace(/^\(- (\d+)\)$/, "-$1")
      if (data === undefined) continue
      decoded.push(`${value.label}=${Object.is(data, -0) ? "-0" : data}`)
    }
    return decoded.join(", ") || undefined
  }
  const input = (key: string, label: string, type: Type, depth = 0): Value | undefined => {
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
    if (!(mask & ts.TypeFlags.Object) || checker.getIndexInfosOfType(type).length > 0 || type.getCallSignatures().length > 0) return undefined
    const fields = new Map<string, Value>()
    for (const [i, field] of checker.getPropertiesOfType(type).entries()) {
      const decl = field.valueDeclaration ?? field.declarations?.[0]
      if (!decl || !ts.isPropertySignature(decl) || (field.flags & ts.SymbolFlags.Optional) !== 0) return undefined
      const fieldValue = input(`${key}_${i}`, `${label}.${field.name}`, checker.getTypeOfSymbolAtLocation(field, decl), depth + 1)
      if (!fieldValue) return undefined
      fields.set(field.name, fieldValue)
    }
    return fields.size > 0 ? { sort: "record", fields, identity: key } : undefined
  }

  const bind = (n: import("typescript").BindingName, value: Value, env: Map<Symbol, Value>): boolean => {
    if (ts.isIdentifier(n)) {
      const key = prog.symbolOf(n)
      if (!key) return false
      env.set(key, value)
      return true
    }
    if (!ts.isObjectBindingPattern(n) || value.sort !== "record") return false
    return n.elements.every((el) => {
      if (el.dotDotDotToken || el.initializer) return false
      const name = el.propertyName ?? el.name
      if (!ts.isIdentifier(name) && !ts.isStringLiteral(name)) return false
      const field = value.fields.get(name.text)
      return field !== undefined && bind(el.name, field, env)
    })
  }

  const params = (fn: FinancialFunction): Value[] | undefined => {
    const values: Value[] = []
    for (const [i, p] of fn.parameters.entries()) {
      if (p.dotDotDotToken || p.questionToken || p.initializer) return undefined
      const val = input(`${fn.pos}_${i}`, p.name.getText(), checker.getTypeAtLocation(p))
      if (!val) return undefined
      values.push(val)
    }
    return values
  }

  const lexical = (expr: import("typescript").Identifier, env: Env, depth: number): Value | undefined => {
    const symbol = prog.symbolOf(expr)
    if (symbol && env.has(symbol)) return env.get(symbol)
    const dec = symbol?.valueDeclaration
    if (dec && ts.isVariableDeclaration(dec) && dec.initializer && dec.getEnd() <= expr.getStart() && (dec.parent.flags & ts.NodeFlags.Const) !== 0)
      return lower(dec.initializer, env, depth + 1)
    if (dec && ts.isParameter(dec) && ts.isIdentifier(dec.name) && !dec.questionToken && !dec.initializer && !dec.dotDotDotToken) {
      const decl = dec.parent
      return input(`${decl.pos}_${decl.parameters.indexOf(dec)}`, dec.name.text, checker.getTypeAtLocation(dec))
    }
    if (dec && ts.isBindingElement(dec) && ts.isObjectBindingPattern(dec.parent) && ts.isParameter(dec.parent.parent)) {
      const p = dec.parent.parent
      const record = !p.initializer && !p.dotDotDotToken ? input(`${p.parent.pos}_${p.parent.parameters.indexOf(p)}`, p.name.getText(), checker.getTypeAtLocation(p)) : undefined
      const key = dec.propertyName ?? dec.name
      if (record && record.sort === "record" && !dec.initializer && !dec.dotDotDotToken && ts.isIdentifier(key)) return record.fields.get(key.text)
    }
    if (knownGlobal(prog, expr, "NaN")) return scalar("number", NAN)
    if (knownGlobal(prog, expr, "Infinity")) return scalar("number", "(_ +oo 11 53)")
    return undefined
  }

  const binary = (expr: import("typescript").BinaryExpression, env: Env, depth: number): Value | undefined => {
    const left = lower(expr.left, env, depth + 1)
    const right = lower(expr.right, env, depth + 1)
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

  const lower = (raw: TsExpression, env: Env = new Map(), depth = 0): Value | undefined => {
    if (depth > 64) return undefined
    const expr = unwrapExpr(ts, raw)
    if (ts.isNumericLiteral(expr)) return scalar("number", fp(Number(expr.text)))
    if (ts.isBigIntLiteral(expr)) return scalar("bigint", BigInt(expr.text.slice(0, -1)).toString())
    if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return scalar("string", jsString(expr.text))
    if (expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword) return scalar("boolean", expr.kind === ts.SyntaxKind.TrueKeyword ? "true" : "false")
    if (ts.isIdentifier(expr)) return lexical(expr, env, depth)
    if (ts.isBinaryExpression(expr)) return binary(expr, env, depth)
    if (ts.isPrefixUnaryExpression(expr)) {
      const operand = lower(expr.operand, env, depth + 1)
      if (!operand) return undefined
      if (expr.operator === ts.SyntaxKind.ExclamationToken) return scalar("boolean", `(not ${truth(operand)})`)
      if (expr.operator === ts.SyntaxKind.MinusToken && operand.sort === "number") return scalar("number", `(fp.neg ${operand.term})`)
      if (expr.operator === ts.SyntaxKind.MinusToken && operand.sort === "bigint") return scalar("bigint", `(- ${operand.term})`)
    }
    if (ts.isConditionalExpression(expr)) {
      const condition = lower(expr.condition, env, depth + 1)
      const yes = lower(expr.whenTrue, env, depth + 1)
      const no = lower(expr.whenFalse, env, depth + 1)
      return condition && yes && no ? choose(truth(condition), yes, no) : undefined
    }
    if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) {
      const object = lower(expr.expression, env, depth + 1)
      const key = ts.isPropertyAccessExpression(expr) ? expr.name.text : ts.isStringLiteral(expr.argumentExpression) ? expr.argumentExpression.text : undefined
      return object?.sort === "record" && key !== undefined ? object.fields.get(key) : undefined
    }
    if (ts.isObjectLiteralExpression(expr)) {
      const fields = new Map<string, Value>()
      for (const property of expr.properties) {
        if (ts.isSpreadAssignment(property)) {
          const spread = lower(property.expression, env, depth + 1)
          if (spread?.sort !== "record") return undefined
          for (const [key, value] of spread.fields) fields.set(key, value)
          continue
        }
        if (!ts.isPropertyAssignment(property) && !ts.isShorthandPropertyAssignment(property)) return undefined
        const key = property.name
        if ((!ts.isIdentifier(key) && !ts.isStringLiteral(key)) || key.text === "__proto__") return undefined
        const value = ts.isShorthandPropertyAssignment(property) ? shorthand(property, env, depth) : lower(property.initializer, env, depth + 1)
        if (!value) return undefined
        fields.set(key.text, value)
      }
      return { sort: "record", fields }
    }
    if (
      ts.isCallExpression(expr) &&
      ts.isPropertyAccessExpression(expr.expression) &&
      ts.isIdentifier(expr.expression.expression) &&
      knownGlobal(prog, expr.expression.expression, "Math")
    ) {
      const method = expr.expression.name.text
      const values = expr.arguments.map((arg) => lower(arg, env, depth + 1))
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

  const shorthand = (p: import("typescript").ShorthandPropertyAssignment, env: Env, depth = 0): Value | undefined => {
    const key = checker.getShorthandAssignmentValueSymbol(p)
    if (!key) return undefined
    const value = env.get(key)
    if (value) return value
    const dec = key.valueDeclaration
    if (dec && ts.isVariableDeclaration(dec) && dec.initializer && (dec.parent.flags & ts.NodeFlags.Const) !== 0) return lower(dec.initializer, env, depth + 1)
    if (dec && ts.isParameter(dec) && ts.isIdentifier(dec.name)) return lexical(dec.name, env, depth)
    return undefined
  }

  const fnValue = (fn: FinancialFunction, args: readonly Value[]): Value | undefined => {
    if (
      !fn.body ||
      args.length !== fn.parameters.length ||
      ("asteriskToken" in fn && fn.asteriskToken !== undefined) ||
      ts.getModifiers(fn)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
    )
      return undefined
    const env = new Map<Symbol, Value>()
    if (!fn.parameters.every((p, i) => bind(p.name, args[i]!, env))) return undefined
    if (!ts.isBlock(fn.body)) return lower(fn.body, env)
    let fuel = 256
    const exec = (stmts: readonly import("typescript").Statement[], state: Env): Value | undefined => {
      if (--fuel <= 0) return undefined
      const [stmt, ...rest] = stmts
      if (!stmt) return undefined
      if (ts.isReturnStatement(stmt)) return stmt.expression ? lower(stmt.expression, state) : undefined
      if (ts.isBlock(stmt)) return exec([...stmt.statements, ...rest], state)
      if (ts.isIfStatement(stmt)) {
        const condition = lower(stmt.expression, state)
        if (!condition) return undefined
        const guard = truth(condition)
        if (guard === "true") return exec([stmt.thenStatement, ...rest], state)
        const yes = guard === "false" ? undefined : exec([stmt.thenStatement, ...rest], state)
        const no = exec(stmt.elseStatement ? [stmt.elseStatement, ...rest] : rest, state)
        return guard === "false" ? no : yes && no ? choose(guard, yes, no) : undefined
      }
      if (ts.isVariableStatement(stmt)) {
        const local = new Map(state)
        for (const d of stmt.declarationList.declarations) {
          const value = d.initializer && lower(d.initializer, local)
          if (!value || !bind(d.name, value, local)) return undefined
        }
        return exec(rest, local)
      }
      if (
        ts.isExpressionStatement(stmt) &&
        ts.isBinaryExpression(stmt.expression) &&
        stmt.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isIdentifier(stmt.expression.left)
      ) {
        const target = prog.symbolOf(stmt.expression.left)
        const value = lower(stmt.expression.right, state)
        if (!target || !state.has(target) || !value) return undefined
        return exec(rest, new Map([...state, [target, value]]))
      }
      if (ts.isEmptyStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isFunctionDeclaration(stmt)) return exec(rest, state)
      return undefined
    }
    return exec(fn.body.statements, env)
  }
  const numericSamples = (): string[] =>
    [...inputs].flatMap(([id, info]) =>
      info.sort === "number"
        ? [`(or ${[-100, -1, -0, 0, 0.1, 0.2, 0.5, 1, 10, 100, 1000, Number.MAX_SAFE_INTEGER, Number.MAX_VALUE].map((n) => `(= ${id} ${bitsOf(n)})`).join(" ")})`]
        : []
    )
  return { lower, shorthand, fnValue, params, declarations, modelText, numericSamples, hasInput: () => inputs.size > 0 }
}

export const owningFunction = (prog: DataflowProgram, n: TsNode): import("typescript").FunctionLikeDeclaration | undefined => {
  for (let p = n.parent; p !== undefined; p = p.parent) if (prog.ts.isFunctionLike(p)) return p as import("typescript").FunctionLikeDeclaration
  return undefined
}
