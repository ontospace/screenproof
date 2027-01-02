import { intrinsic } from "./float-object-intrinsics"
import { demand, observe } from "./float-demand"
// Lower primitive operations and their safety obligations without erasing JavaScript coercions.
import { snapshotArray } from "./float-array"
import { typedWidths } from "./float-types"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import {
  bool,
  value,
  concreteValue,
  equalValues,
  nullish,
  num,
  OBJECT,
  UNDEF,
  symbolCell,
  textValue,
  toNumber,
  truthOf,
  type FloatModel,
  type FlowState,
  type Frame,
  type Value,
} from "./float-model"
import { all, any, choose, constOf, FALSE, literal, not, ONE, term, TRUE, validLength, ZERO, type Term } from "./float-terms"
import { excludesType } from "./float-untyped"

const arithmetic = new Map([
  ["+", "plus"],
  ["-", "minus"],
  ["*", "times"],
  ["/", "divide"],
  ["%", "mod"],
] as const)
const relational = new Map([
  ["<", "lt"],
  ["<=", "le"],
  [">", "gt"],
  [">=", "ge"],
] as const)
const intMath = new Map([
  ["floor", "floor"],
  ["trunc", "trunc"],
  ["ceil", "ceil"],
  ["round", "round"],
  ["sqrt", "sqrt"],
  ["abs", "abs"],
] as const)

export const liveBuiltin = async (m: FloatModel, e: TsExpression, name: string): Promise<boolean> => {
  const { ts } = m
  const u = unwrapExpr(ts, e)
  if (!ts.isIdentifier(u) || u.text !== name) return false
  const sym = await m.prog.symbolOf(u)
  if (sym === undefined) return true
  return (sym.declarations ?? []).every((d) => d.getSourceFile().fileName.endsWith("/lib.sp-dataflow.d.ts"))
}

export const numberProperty = (name: string): number | undefined => {
  switch (name) {
    case "MAX_SAFE_INTEGER":
      return Number.MAX_SAFE_INTEGER
    case "MIN_SAFE_INTEGER":
      return Number.MIN_SAFE_INTEGER
    case "MAX_VALUE":
      return Number.MAX_VALUE
    case "MIN_VALUE":
      return Number.MIN_VALUE
    case "POSITIVE_INFINITY":
      return Infinity
    case "NEGATIVE_INFINITY":
      return -Infinity
    case "NaN":
      return NaN
    case "EPSILON":
      return Number.EPSILON
    default:
      return undefined
  }
}

const overflowLiteral = (m: FloatModel, s: FlowState, node: TsNode, a: Term, b: Term, result: Term, frame?: Frame, rangeCheck = true): void => {
  const left = constOf(a),
    right = constOf(b),
    output = constOf(result)
  if (typeof left !== "number" || typeof right !== "number" || typeof output !== "number") return
  if (Number.isNaN(output) || (rangeCheck && Number.isInteger(left) && Number.isInteger(right) && !Number.isSafeInteger(output))) {
    m.offer(
      s,
      {
        node,
        code: "ts/integer-overflow-nan",
        bad: TRUE,
        message: Number.isNaN(output) ? `Expression \`${node.getText()}\` evaluates to NaN.` : `Integer expression \`${node.getText()}\` exceeds the safe-integer range.`,
        property: "arithmetic stays in the supported numeric range",
        remediation: "Validate the operands or use BigInt for exact integer arithmetic.",
        witness: { result },
      },
      frame
    )
  }
}

const exactDecimal = (m: FloatModel, node: TsExpression): { n: bigint; d: bigint } | undefined => {
  const { ts } = m
  const expr = unwrapExpr(ts, node)
  if (ts.isNumericLiteral(expr)) {
    const raw = expr.getText().replaceAll("_", "")
    const match = /^(\d*)(?:\.(\d*))?(?:e([+-]?\d+))?$/i.exec(raw)
    if (match === null) return undefined
    const fraction = match[2] ?? ""
    const exp = Number(match[3] ?? 0) - fraction.length
    if (Math.abs(exp) > 1000) return undefined
    const dig = BigInt((match[1] ?? "") + fraction)
    return exp >= 0 ? { n: dig * 10n ** BigInt(exp), d: 1n } : { n: dig, d: 10n ** BigInt(-exp) }
  }
  if (ts.isPrefixUnaryExpression(expr) && [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken].includes(expr.operator)) {
    const q = exactDecimal(m, expr.operand)
    return q !== undefined && expr.operator === ts.SyntaxKind.MinusToken ? { n: -q.n, d: q.d } : q
  }
  if (!ts.isBinaryExpression(expr)) return undefined
  const a = exactDecimal(m, expr.left),
    b = exactDecimal(m, expr.right)
  if (a === undefined || b === undefined) return undefined
  if (expr.operatorToken.kind === ts.SyntaxKind.PlusToken) return { n: a.n * b.d + b.n * a.d, d: a.d * b.d }
  if (expr.operatorToken.kind === ts.SyntaxKind.MinusToken) return { n: a.n * b.d - b.n * a.d, d: a.d * b.d }
  return undefined
}

// Relative to strict equality with an actual number, all non-numbers
// behave exactly like NaN. Keep this projection local to that operation:
// in particular it is neither ToNumber nor a model of Object.is.
const numericComparands = new WeakMap<Value, Term>()
const strictNumericComparison = (m: FloatModel, a: Value, b: Value): Term | undefined => {
  const [other, known] = a.kind === "opaque" ? [a, b] : [b, a]
  if (other.kind !== "opaque" || known.kind !== "number" || constOf(nullish(known)) !== false) return
  let projected = numericComparands.get(other)
  if (!projected) {
    projected = m.fresh(other.reason + " for strict numeric equality", "Float64", false)
    numericComparands.set(other, projected)
  }
  return all([not(nullish(other)), term("eq", projected, known.scalar)])
}

export const applyBinary = (m: FloatModel, s: FlowState, node: TsExpression, token: string, a: Value, b: Value, frame?: Frame): Value => {
  const result = evaluateBinary(m, s, node, token, a, b, frame)
  if (result.kind === "bool" && m.compareInput && s.concrete && !s.gaps.size && !s.effects) m.compareInput(node, token, a, b, result, frame?.invocation)
  return result
}

const evaluateBinary = (m: FloatModel, s: FlowState, node: TsExpression, token: string, a: Value, b: Value, frame?: Frame): Value => {
  if (["===", "!==", "==", "!="].includes(token) && (a.kind === "nil" || b.kind === "nil")) {
    observe(a)
    observe(b)
  } else {
    demand(s, a)
    demand(s, b)
  }
  const an = toNumber(a),
    bn = toNumber(b)
  const div = token === "/" || token === "%"
  if (div) {
    const bnText = m.ts.isBinaryExpression(node) ? node.right.getText() : "divisor"
    m.offer(
      s,
      {
        node,
        code: "ts/div-by-zero",
        ...(bn !== undefined ? { bad: term("zero", bn), witness: { divisor: bn } } : { why: "divisor coercion is unmodelled" }),
        property: `${bnText} !== 0`,
        message: `Divisor \`${bnText}\` can be 0 in \`${node.getText()}\`.`,
        remediation: "Guard the numeric divisor against zero on every path.",
      },
      frame
    )
  }
  if (token === "===" || token === "!==" || token === "==" || token === "!=") {
    const eq = token.length === 2 ? equalValues(a, b, "loose") : (equalValues(a, b) ?? strictNumericComparison(m, a, b))
    if ((token === "===" || token === "==") && a === b && (a.kind === "number" || a.kind === "opaque")) {
      m.offer(
        s,
        {
          node,
          code: "ts/integer-overflow-nan",
          ...(a.kind === "number" ? { bad: all([not(nullish(a)), term("nan", a.scalar)]) } : { why: "operand type is unmodelled" }),
          property: `${node.getText()} is reflexive`,
          message: `Self-equality \`${node.getText()}\` can be false for NaN.`,
          remediation: "Use Number.isNaN to test for NaN or narrow the value to a finite number.",
        },
        frame
      )
    }
    if (m.ts.isBinaryExpression(node) && constOf(eq) !== undefined && a.kind === "number" && b.kind === "number") {
      const left = exactDecimal(m, node.left),
        right = exactDecimal(m, node.right)
      if (left !== undefined && right !== undefined && (left.n * right.d === right.n * left.d) !== constOf(eq)) {
        m.offer(
          s,
          {
            node,
            code: "ts/integer-overflow-nan",
            bad: TRUE,
            property: "Float64 comparison agrees with exact decimal arithmetic",
            message: `Float64 rounding changes the decimal comparison \`${node.getText()}\`.`,
            remediation: "Use integer minor units or compare with a tolerance appropriate to the domain.",
            witness: { left: a.scalar, right: b.scalar },
          },
          frame
        )
      }
    }
    if (eq === undefined) return m.unknown(`equality ${node.getText()}`)
    return bool(token.startsWith("!") ? not(eq) : eq)
  }
  const rel = relational.get(token as "<")
  if (rel !== undefined) {
    if (a.kind === "string" && b.kind === "string" && a.text !== undefined && b.text !== undefined && constOf(nullish(a)) === false && constOf(nullish(b)) === false) {
      switch (rel) {
        case "lt":
          return bool(a.text < b.text)
        case "le":
          return bool(a.text <= b.text)
        case "gt":
          return bool(a.text > b.text)
        case "ge":
          return bool(a.text >= b.text)
      }
    }
    if (a.kind !== "string" || b.kind !== "string") {
      if (an !== undefined && bn !== undefined) return bool(term(rel, an, bn))
    }
    return m.unknown(`comparison ${node.getText()}`)
  }
  if (token === "+" && (a.kind === "string" || b.kind === "string")) {
    const ac = concreteValue(a),
      bc = concreteValue(b)
    if (ac !== undefined && bc !== undefined) return textValue(String(ac) + String(bc))
    return m.unknown(`string concatenation ${node.getText()}`)
  }
  if (an === undefined || bn === undefined) return m.unknown(`arithmetic ${node.getText()}`)
  const op = arithmetic.get(token as "+")
  if (op !== undefined) {
    const result = term(op, an, bn)
    overflowLiteral(m, s, node, an, bn, result, frame, !div)
    return num(result)
  }
  if (token === "**") {
    const l = constOf(an),
      r = constOf(bn)
    const result = typeof l === "number" && typeof r === "number" ? literal(l ** r) : r === 0 ? literal(1) : r === 1 ? an : r === 2 ? term("square", an) : undefined
    if (result !== undefined) {
      overflowLiteral(m, s, node, an, bn, result, frame)
      return num(result)
    }
  }
  const l = constOf(an),
    r = constOf(bn)
  if (token === "|" && r === 0) return num(term("int32", an))
  if (token === "|" && l === 0) return num(term("int32", bn))
  if (typeof r === "number") {
    const shift = token === ">>" ? "signedShift" : token === ">>>" ? "unsignedShift" : token === "<<" ? "leftShift" : undefined
    if (shift !== undefined) return num(term(shift, an, literal(2 ** (r & 31))))
  }
  if (token === "|" || token === "&" || token === "^") return num(term(token === "|" ? "bitOr" : token === "&" ? "bitAnd" : "bitXor", an, bn))
  if (typeof l === "number" && typeof r === "number") {
    switch (token) {
      case "<<":
        return num(l << r)
      case ">>":
        return num(l >> r)
      case ">>>":
        return num(l >>> r)
    }
  }
  return m.unknown(`operator ${token}`)
}

const allocationNames = new Set([
  "Array",
  "Int8Array",
  "Uint8Array",
  "Uint8ClampedArray",
  "Int16Array",
  "Uint16Array",
  "Int32Array",
  "Uint32Array",
  "Float16Array",
  "Float32Array",
  "Float64Array",
  "BigInt64Array",
  "BigUint64Array",
])
export const isAllocationName = (name: string): boolean => allocationNames.has(name)

export const allocateArray = (
  m: FloatModel,
  s: FlowState,
  node: TsExpression,
  name: string,
  args: readonly Value[],
  frame?: Frame
): { readonly result: Value; readonly valid: Term } => {
  const arg = args[0]
  if (name === "Array" && (args.length !== 1 || (arg?.kind !== "number" && arg?.kind !== "opaque"))) {
    const fields = new Map(args.map((v, i) => [String(i), v]))
    return { result: m.allocate(s, "array", node.getText(), { fields, length: literal(args.length) }), valid: TRUE }
  }
  const source = name !== "Array" && arg?.kind === "ref" && constOf(nullish(arg)) === false ? s.heap.get(arg.id) : undefined
  const copy = source?.kind === "array" && source.length && !source.getters?.size && !source.fields.has(Symbol.iterator) ? source : undefined
  if (copy?.typedArrayKind && name.startsWith("Big") !== copy.typedArrayKind.startsWith("Big")) return { result: UNDEF, valid: FALSE }
  const count = copy?.length ?? (name === "Array" ? (arg?.kind === "number" ? arg.scalar : undefined) : arg === undefined ? ZERO : toNumber(arg))
  if (count === undefined) {
    m.offer(
      s,
      {
        node,
        code: "ts/integer-overflow-nan",
        property: "allocation length is valid",
        message: "Allocation length conversion cannot be checked.",
        remediation: "Use a numeric length explicitly.",
        why: "allocation length coercion is unmodelled",
      },
      frame
    )
    return { result: m.unknown(`allocation length for ${name}`), valid: TRUE }
  }
  const countMode = name === "Array" && arg !== undefined ? not(nullish(arg)) : TRUE
  const normalized = name === "Array" || copy ? count : choose(term("nan", count), ZERO, term("trunc", count))
  const limit = Math.floor(Number.MAX_SAFE_INTEGER / (typedWidths[name] ?? 1))
  const validCount = name === "Array" ? validLength(normalized) : all([term("ge", normalized, ZERO), term("le", normalized, literal(limit))])
  const valid = any([not(countMode), validCount])
  m.offer(
    s,
    {
      node,
      code: "ts/integer-overflow-nan",
      bad: not(valid),
      property: `${name} allocation length is valid`,
      message: `\`${node.getText()}\` can receive a length that throws RangeError.`,
      remediation: name === "Array" ? "Validate an integral length in [0, 2^32 - 1] before allocation." : "Validate the converted length before allocating.",
      witness: { length: count },
    },
    frame
  )
  const length = choose(countMode, choose(term("zero", normalized), ZERO, normalized), ONE)
  const dense = name === "Array" ? any([not(countMode), term("zero", length)]) : TRUE
  if (copy && arg?.kind === "ref") {
    // The new store has its own fixed length. Share the immutable pre-state
    // so a later read through the source and the copy cannot disagree on
    // an input slot that had not yet been observed when the copy was made.
    const source = snapshotArray(m, s, copy)
    if (copy.view?.kind !== "subarray") s.heap.edit(arg.id).view = { kind: "slice", source, start: ZERO }
    const copied = m.allocate(s, "array", node.getText(), { length, dense: TRUE, typedArrayKind: name, typedArrayLimit: limit, view: { kind: "typed-copy", source, target: name } })
    return { result: copied, valid }
  }
  const content =
    name === "Array" ? { sample: UNDEF } : { sample: name.startsWith("Big") ? m.unknown("BigInt typed element") : num(ZERO), typedArrayKind: name, typedArrayLimit: limit }
  return { result: m.allocate(s, "array", node.getText(), { length, dense, ...content }), valid }
}

export const callPrimitive = async (
  m: FloatModel,
  s: FlowState,
  node: import("../../lang/ts").CallExpression,
  args: readonly Value[],
  frame?: Frame
): Promise<Value | undefined> => {
  const { ts } = m
  const callee = unwrapExpr(ts, node.expression)
  if (ts.isIdentifier(callee)) {
    if ((await liveBuiltin(m, callee, "Boolean")) && args[0] !== undefined) return bool(truthOf(observe(args[0])))
    if ((await liveBuiltin(m, callee, "isNaN")) || (await liveBuiltin(m, callee, "isFinite"))) {
      // The global predicates apply ToNumber. The Number methods below
      // instead reject inputs of a different type without coercion.
      const n = toNumber(args[0] ?? UNDEF)
      return n === undefined ? undefined : bool(term(callee.text === "isNaN" ? "nan" : "finite", n))
    }
    if (await liveBuiltin(m, callee, "Number")) {
      const n = args[0] === undefined ? ZERO : toNumber(args[0])
      if (n === undefined) return m.unknown("Number coercion")
      if (constOf(n) !== undefined && Number.isNaN(constOf(n))) {
        m.offer(
          s,
          {
            node,
            code: "ts/integer-overflow-nan",
            bad: TRUE,
            property: "Number conversion produces a number",
            message: `\`${node.getText()}\` evaluates to NaN.`,
            remediation: "Validate the input before converting it to a number.",
          },
          frame
        )
      }
      return num(n)
    }
    if (await liveBuiltin(m, callee, "Error")) return OBJECT
    if ((await liveBuiltin(m, callee, "parseInt")) || (await liveBuiltin(m, callee, "parseFloat"))) {
      const ac = args[0] === undefined ? undefined : concreteValue(args[0])
      const bc = args[1] === undefined ? undefined : concreteValue(args[1])
      if (ac === undefined || (args.length > 1 && typeof bc !== "number")) return m.unknown("number parsing")
      const n = callee.text === "parseInt" ? parseInt(String(ac), bc as number | undefined) : parseFloat(String(ac))
      if (Number.isNaN(n)) overflowLiteral(m, s, node, literal(0), literal(0), literal(n), frame)
      return num(n)
    }
    return undefined
  }
  if (!ts.isPropertyAccessExpression(callee)) return undefined
  const name = callee.name.text
  const base = unwrapExpr(ts, callee.expression)
  if (m.replayingInput && name === "UTC" && (await liveBuiltin(m, base, "Date"))) {
    // UTC has no host time zone dependency. Keep omitted parameters
    // distinct from explicit undefined. Only coerce known primitives.
    const parts = args.slice(0, 7).map((v) => constOf(toNumber(v)))
    if (!parts.every((x): x is number => typeof x === "number")) return
    const [year = NaN, ...rest] = parts
    return num(Date.UTC(year, ...rest))
  }
  if ((await liveBuiltin(m, base, "Array")) && name === "isArray") {
    const target = args[0] ?? UNDEF
    const obj = target.kind === "ref" ? s.heap.get(target.id) : undefined
    if (target.kind === "opaque" || target.kind === "known-object" || (obj?.kind === "record" && obj.external) || m.runtimeInputs.has(target))
      return bool(all([not(nullish(target)), m.fresh("Array.isArray", "Bool", false)]))
    return bool(target.kind === "ref" && s.heap.get(target.id)?.kind === "array" && !s.heap.get(target.id)?.typedArrayKind ? not(nullish(target)) : FALSE)
  }
  if ((await liveBuiltin(m, base, "Object")) && name === "is" && args.length === 2) {
    const e = equalValues(args[0]!, args[1]!, "same")
    return e === undefined ? m.unknown("Object.is operands") : bool(e)
  }
  if ((await liveBuiltin(m, base, "Object")) && name === "freeze" && args[0]?.kind === "ref") {
    const old = s.heap.get(args[0].id)
    if (old !== undefined) s.heap.set(args[0].id, { ...old, frozen: true })
    return args[0]
  }
  if ((await liveBuiltin(m, base, "Number")) && args[0] !== undefined) {
    const a = args[0]
    const op = name === "isFinite" ? "finite" : name === "isNaN" ? "nan" : name === "isInteger" ? "integer" : name === "isSafeInteger" ? "safe" : undefined
    if (op !== undefined && (a.kind !== "opaque" || excludesType(a, "number"))) return a.kind === "number" ? bool(all([not(nullish(a)), term(op, a.scalar)])) : bool(FALSE)
  }
  if (!(await liveBuiltin(m, base, "Math"))) return undefined
  const operands = args.map(toNumber)
  const sqrt = { node, code: "ts/integer-overflow-nan", property: "square root operand is non-negative" } as const
  const negative = { message: `\`${node.getText()}\` can evaluate to NaN on a negative operand.`, remediation: "Guard the square root operand against negative values." }
  if (!operands.every((a): a is Term => a !== undefined)) {
    if (name === "sqrt") m.offer(s, { ...sqrt, ...negative, why: "square root operand coercion is unmodelled" }, frame)
    return m.unknown(`Math.${name} argument coercion`)
  }
  if (name === "max" || name === "min") {
    return num(operands.reduce((x, y) => term(name, x, y), literal(name === "max" ? -Infinity : Infinity)))
  }
  if (name === "pow" && args.length === 2) return applyBinary(m, s, node, "**", args[0]!, args[1]!, frame)
  const a = operands[0]
  if (a !== undefined) {
    const op = intMath.get(name as "floor")
    if (op !== undefined) {
      const result = term(op, a)
      if (op === "sqrt") m.offer(s, { ...sqrt, ...negative, bad: term("lt", a, ZERO), witness: { operand: a } }, frame)
      return num(result)
    }
    const x = constOf(a)
    if (typeof x === "number") {
      const r = name === "asin" ? Math.asin(x) : name === "acos" ? Math.acos(x) : name === "round" ? Math.round(x) : undefined
      if (r !== undefined) {
        if (Number.isNaN(r)) overflowLiteral(m, s, node, literal(0), literal(0), literal(r), frame)
        return num(r)
      }
    }
  }
  return undefined
}

export const bindKnownGlobals = async (m: FloatModel, e: import("../../lang/ts").Identifier): Promise<Value | undefined> => {
  if ((await symbolCell(m, e)) !== undefined && !(await liveBuiltin(m, e, e.text))) return undefined
  if (e.text === "NaN") return num(NaN)
  if (e.text === "Infinity") return num(Infinity)
  if (m.replayingInput && (await liveBuiltin(m, e, "Date"))) return value({ kind: "known-object", callable: true })
  if (e.text === "Object" && (await liveBuiltin(m, e, "Object"))) return intrinsic("Object")
  if (["Number", "Reflect", "Array", "Promise", "Map", "Set", "String", "Boolean", "Function"].includes(e.text)) return value({ kind: "known-object", callable: true })
  if (["Math", "console", "JSON", "Reflect"].includes(e.text)) return OBJECT
  return undefined
}
