import type { IrArrayEdit, IrBinOp } from "./types"

/** Values for counterexample validation. This interpreter never runs a source
 * file. Unsupported operations interrupt the replay and supply no evidence. */
export interface Row {
  [key: string]: Value
}
export type Value = string | number | bigint | boolean | undefined | null | Value[] | Row | Set<Value> | Map<Value, Value>
export const noReplay = (): never => {
  throw new RangeError("No complete contract replay")
}
export const truth = (v: Value): boolean => (typeof v === "boolean" ? v : noReplay())
export const numeric = (v: Value): number => (typeof v === "number" ? v : noReplay())
const text = (v: Value): string => (typeof v === "string" ? v : noReplay())
export const array = (v: Value): Value[] => (Array.isArray(v) && v.length <= 8192 ? v : noReplay())
export const row = (v: Value): Row => (v !== null && typeof v === "object" && !Array.isArray(v) && !(v instanceof Map || v instanceof Set) ? v : noReplay())
export const lengthOf = (v: Value): number => (typeof v === "string" || Array.isArray(v) ? v.length : v instanceof Map || v instanceof Set ? v.size : noReplay())
export const boundedLength = (n: number): number => (Number.isInteger(n) && n >= 0 && n <= 8192 ? n : noReplay())
const boundedString = (str: string): string => {
  boundedLength(str.length)
  return str
}
const boundedInteger = (v: bigint): bigint => (v.toString(2).length <= 4096 ? v : noReplay())

export const displayValue = (value: Value): string => {
  if (value === null || value === undefined) return String(value)
  if (typeof value === "bigint") return value.toString() + "n"
  if (typeof value === "string") return JSON.stringify(value)
  if (typeof value === "number") return Object.is(value, -0) ? "-0" : String(value)
  if (typeof value === "boolean") return String(value)
  if (Array.isArray(value) && (value.length > 8192 || Object.keys(value).length !== value.length)) {
    const entries = Object.entries(value)
    boundedLength(entries.length)
    return "Object.assign(new Array(" + value.length + "), {" + entries.map(([i, v]) => i + ": " + displayValue(v)).join(", ") + "})"
  }
  if (Array.isArray(value)) return "[" + value.map(displayValue).join(", ") + "]"
  if (value instanceof Set) return "new Set(" + displayValue([...value]) + ")"
  if (value instanceof Map) return "new Map(" + displayValue([...value]) + ")"
  return (
    "{" +
    Object.entries(value)
      .map(([k, v]) => JSON.stringify(k) + ": " + displayValue(v))
      .join(", ") +
    "}"
  )
}

const primitive = (v: Value): v is null | undefined | boolean | string | number | bigint => v === null || typeof v !== "object"
// Only primitive conversions are free of user-defined valueOf/toString.
export const numberOperand = (v: Value): number => (primitive(v) && typeof v !== "bigint" ? Number(v) : noReplay())
export const replayBinary = (op: IrBinOp, a: Value, b: Value, strict: boolean): Value => {
  if (op === "==" || op === "!=" || op === "<==>") {
    if (!strict && a != null && b != null && typeof a !== typeof b) return noReplay()
    const same = a === b || (!strict && a == null && b == null)
    return op === "!=" ? !same : same
  }
  if (op === "in" || op === "!in") {
    // This is IR membership. Source-level JS "in" on a dictionary also
    // searches prototypes, so lower-expr rejects that separate operation.
    if (typeof a === "string" && b && typeof b === "object" && !(b instanceof Map) && !(b instanceof Set) && !Array.isArray(b)) {
      return (op === "in") === Object.prototype.propertyIsEnumerable.call(b, a)
    }
    const has =
      b instanceof Set || b instanceof Map ? b.has(a) : Array.isArray(b) ? array(b).includes(a) : typeof b === "string" && typeof a === "string" ? b.includes(a) : noReplay()
    return op === "in" ? has : !has
  }
  if (op === "+" && Array.isArray(a) && Array.isArray(b)) {
    boundedLength(a.length + b.length)
    return a.concat(b)
  }
  if (op === "+" && primitive(a) && primitive(b) && (typeof a === "string" || typeof b === "string")) return boundedString(String(a) + String(b))
  if ((typeof a === "string" && typeof b === "string") || (typeof a === "number" && typeof b === "number") || (typeof a === "bigint" && typeof b === "bigint")) {
    if (op === "<") return a < b
    if (op === "<=") return a <= b
    if (op === ">") return a > b
    if (op === ">=") return a >= b
  }
  if (typeof a === "bigint" && typeof b === "bigint") {
    if (op === "+") return boundedInteger(a + b)
    if (op === "-") return boundedInteger(a - b)
    if (op === "*") return boundedInteger(a * b)
    if (op === "/") return a / b
    if (op === "%") return a % b
  }
  if (primitive(a) && primitive(b) && typeof a !== "bigint" && typeof b !== "bigint") {
    const l = numberOperand(a),
      r = numberOperand(b)
    if (op === "<") return l < r
    if (op === "<=") return l <= r
    if (op === ">") return l > r
    if (op === ">=") return l >= r
    if (op === "+") return l + r
    if (op === "-") return l - r
    if (op === "*") return l * r
    if (op === "/") return l / r
    if (op === "%") return l % r
  }
  return noReplay()
}

export const replayArrayEdit = (edit: IrArrayEdit, args: readonly Value[]): Value => {
  const receiver = array(args[0])
  const items: Value[] = []
  for (let i = 1; i < args.length; i++) {
    if (edit.spread.includes(i - 1)) {
      for (const value of array(args[i])) items.push(value)
    } else items.push(args[i])
    boundedLength(items.length)
  }
  switch (edit.operation) {
    case "push":
      boundedLength(receiver.length + items.length)
      return receiver.push(...items)
    case "unshift":
      boundedLength(receiver.length + items.length)
      return receiver.unshift(...items)
    case "pop":
      return receiver.pop()
    case "shift":
      return receiver.shift()
    case "reverse":
      return receiver.reverse()
  }
}

export const replayBuiltin = (name: string, args: readonly Value[]): Value => {
  const [a, b, c] = args
  switch (name) {
    case "OptionIsSome":
      return a !== undefined && a !== null
    case "Some":
    case "SpReadSlot":
    case "SpReadSlots":
    case "SpWrapSlots":
      return a
    case "None":
      return undefined
    case "Null":
      return null
    case "SpInvokedAnswer":
      return typeof b === "string" ? truth(a) : noReplay()
    case "SpObservedAnswer":
      return b === true && typeof c === "string" && c === args[3] ? truth(a) : noReplay()
    case "SpJsIsTruthy":
    case "SpTextIsTruthy":
      return Boolean(a)
    case "SpTextEqualsString":
    case "SpJsStrictEqual":
      return a === b
    case "SpJsSameValue":
    case "JsSameValue":
      return Object.is(a, b)
    case "IsFinite":
      return Number.isFinite(a)
    case "IsNaN":
      return Number.isNaN(a)
    case "SpNumberOfBigInt":
      return typeof a === "bigint" ? Number(a) : noReplay()
    case "SpBigIntOfNumber":
      return typeof a === "bigint" ? a : typeof a === "number" && Number.isInteger(a) ? BigInt(a) : noReplay()
    case "IsSafeInt":
      return Number.isSafeInteger(a)
    case "IsInteger":
      return Number.isInteger(a)
    case "MathSqrt":
      return Math.sqrt(numberOperand(a))
    case "MathMin":
      return Math.min(numberOperand(a), numberOperand(b))
    case "MathMax":
      return Math.max(numberOperand(a), numberOperand(b))
    case "MathAbs":
      return Math.abs(numberOperand(a))
    case "MathRound":
      return Math.round(numberOperand(a))
    case "MathFloor":
      return Math.floor(numberOperand(a))
    case "MathCeil":
      return Math.ceil(numberOperand(a))
    case "MathSign":
    case "MathSignReal":
      return Math.sign(numberOperand(a))
    case "MathTrunc":
      return Math.trunc(numberOperand(a))
    case "IntPow":
      return numberOperand(a) ** numberOperand(b)
    case "IntToString":
      return typeof a === "bigint" ? String(a) : String(numeric(a))
    case "BoolToString":
      return String(truth(a))
    case "JsIntDiv":
      return replayBinary("/", a, b, true)
    case "JsIntMod":
      return replayBinary("%", a, b, true)
    case "MapGet":
    case "MapGetOption":
      return a instanceof Map ? a.get(b) : noReplay()
    case "MapCopy":
      return a instanceof Map ? new Map(a) : noReplay()
    case "SpFromEntries":
      return a instanceof Map && [...a.keys()].every((k) => typeof k === "string") ? Object.fromEntries(a as Map<string, Value>) : noReplay()
    case "SpObjectKeys":
      return Object.keys(row(a))
    case "SpInsertKey":
      return Object.keys(Object.fromEntries([...array(a).map((k) => [text(k), true]), [text(b), true]]))
    case "SetCopy":
      return a instanceof Set ? new Set(a) : noReplay()
    case "SeqDrop":
      return array(a).slice(Math.max(0, numeric(b)))
    case "SeqTake":
      return array(a).slice(0, Math.max(0, numeric(b)))
    case "SeqAppendJs":
      return replayBinary("+", array(a), array(b), true)
    case "SpLiteralKeys":
    case "SeqCopy":
      return array(a).slice()
    case "SeqToSet":
      return new Set(array(a))
    case "SeqAt":
    case "SeqAtOption":
      return array(a).at(numeric(b))
    case "SeqSlice":
      return array(a).slice(numeric(b), numeric(c))
    case "SeqReverse":
      return array(a).slice().reverse()
    case "SeqIncludes":
      return array(a).includes(b)
    case "SeqIncludesFrom":
      return array(a).includes(b, numeric(c))
    case "SeqIndexOf":
      return array(a).indexOf(b)
    case "SeqIndexOfClamp":
      return array(a).indexOf(b, numeric(c))
    case "SeqLastIndexOf":
      return array(a).lastIndexOf(b)
    case "SeqLastIndexOfClamp":
      return array(a).lastIndexOf(b, numeric(c))
    case "StrTrim":
      return text(a).trim()
    case "StrTrimLeft":
      return text(a).trimStart()
    case "StrTrimRight":
      return text(a).trimEnd()
    case "StrToLower":
      return text(a).toLowerCase()
    case "StrToUpper":
      return text(a).toUpperCase()
    case "StrStartsWith":
      return text(a).startsWith(text(b))
    case "StrStartsWithAt":
      return text(a).startsWith(text(b), numeric(c))
    case "StrEndsWith":
      return text(a).endsWith(text(b))
    case "StrEndsWithAt":
      return text(a).endsWith(text(b), numeric(c))
    case "StrIncludes":
      return text(a).includes(text(b))
    case "StrIndexOf":
      return text(a).indexOf(text(b))
    case "StrIndexOfClamp":
      return text(a).indexOf(text(b), numeric(c))
    case "StrLastIndexOf":
      return text(a).lastIndexOf(text(b))
    case "StrLastIndexOfClamp":
      return text(a).lastIndexOf(text(b), numeric(c))
    case "StrSlice":
      return text(a).slice(numeric(b), numeric(c))
    case "StrSubstring":
      return text(a).substring(numeric(b), numeric(c))
    case "StrPadStart":
      return text(a).padStart(boundedLength(numeric(b)), text(c))
    case "StrPadEnd":
      return text(a).padEnd(boundedLength(numeric(b)), text(c))
    case "StrRepeat": {
      const count = boundedLength(numeric(b))
      boundedLength(text(a).length * count)
      return text(a).repeat(count)
    }
    case "StrSplit":
      return text(a).split(text(b))
    case "StrSplitMaybe":
      return b === undefined ? [text(a)] : text(a).split(b === null ? "null" : text(b))
    case "SpJoinSeparator":
      return a === undefined ? "," : a === null ? "null" : text(a)
    case "StrJoin":
    case "StrJoinSlots":
      return boundedString(
        array(a)
          .map((item) => (item == null ? "" : text(item)))
          .join(text(b))
      )
    case "StrCharAt":
      return text(a).charAt(numeric(b))
    case "SpUtf16CharCodeAt":
      return text(a).charCodeAt(numeric(b))
    case "SpUtf16CodePointAt":
      return text(a).codePointAt(numeric(b))
    case "SpUtf16At":
      return text(a).at(numeric(b))
    case "SpUtf16Index":
      return text(a)[numeric(b)]
    case "SpUtf16Iterator":
      return [...text(a)]
    case "SpUtf16IndexInput":
      return numeric(a)
    case "SpUtf16KeyFromNumber":
      return numeric(a)
    case "SpUtf16IndexFromNumber":
      return Number.isNaN(a) ? 0 : Math.trunc(numeric(a))
    case "SpUtf16LastPosFromNumber":
      return Number.isNaN(b) ? text(a).length : Math.trunc(numeric(b))
    case "SpUtf16FromCodeNumber":
    case "SpUtf16FromCharCode":
      return String.fromCharCode(numeric(a))
    case "SpUtf16StringOrder":
      if (a === undefined || b === undefined) return false
      if (a === null || b === null) return noReplay()
      return a === b ? truth(args[3]) : truth(c) ? text(b) < text(a) : text(a) < text(b)
    case "SpUtf16StringEq":
      return a === b
    case "SpUtf16MaybeStringEq":
      return replayBinary("==", a, b, truth(c))
    case "SpUtf16NumberFromInt":
      return numeric(a)
    case "SpUtf16Exact":
    case "SpUtf16ExactReal":
      return numeric(a)
    case "SpUtf16ExactString":
      return text(a)
    case "SpUtf16NumberIsFinite":
      return Number.isFinite(a)
    case "SpUtf16NumberIsTruthy":
      return Boolean(numeric(a))
    case "SpUtf16NumberNaN":
      return NaN
    case "SpUtf16NumberEq":
      return numeric(a) === numeric(b)
    case "SpUtf16NumberLt":
      return numeric(a) < numeric(b)
    case "SpUtf16NumberLe":
      return numeric(a) <= numeric(b)
    case "SpUtf16NumberAdd":
      return numeric(a) + numeric(b)
    case "SpUtf16NumberSub":
      return numeric(a) - numeric(b)
    default:
      return noReplay()
  }
}
