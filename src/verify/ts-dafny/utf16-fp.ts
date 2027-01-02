import { mapAsync } from "../../lang/ts/async"
import { cannotEncode, term, type Term } from "./number-order"
import type { IrBinOp, IrExpr } from "./types"
import { utf16OperatedPositions } from "./utf16-operands"

const TAGGED_COMPARISONS: Readonly<Partial<Record<string, IrBinOp>>> = {
  SpUtf16NumberEq: "==",
  SpUtf16NumberLt: "<",
  SpUtf16NumberLe: "<=",
}

/** A wrapped Number can still be fractional in the binary64 domain.
 * Compare its integer part with the tagged payload, retaining the sign
 * of the discarded fraction and the distinction between NaN and a value.
 */
export const numericUtf16Comparison = async (
  name: string,
  args: readonly IrExpr[],
  value: (e: IrExpr) => Term | Promise<Term>,
  fp: boolean,
  compare: (op: IrBinOp, x: Term, y: Term) => Term
): Promise<Term | undefined> => {
  const op = TAGGED_COMPARISONS[name]
  if (op === undefined || args.length !== 2) return undefined
  const wrapped = args.map((arg) => (arg.kind === "call" && arg.name === "SpUtf16NumberFromInt" ? arg.args[0] : undefined))
  const values = await mapAsync(wrapped, async (arg) => (arg === undefined ? undefined : await value(arg)))
  const [left, right] = values
  const leftIsFloat = left?.form === "rank"
  const rightIsFloat = right?.form === "rank"
  if (!leftIsFloat && !rightIsFloat) return undefined
  if (leftIsFloat && rightIsFloat) return compare(op, left, right)
  const float = leftIsFloat ? left : right!
  const other = leftIsFloat ? right : left
  if (other && other.form !== "integer") return cannotEncode()
  const tagged: IrExpr = other === undefined ? (await value(args[leftIsFloat ? 1 : 0]!)).expr : { kind: "call", name: "SpUtf16NumberFromInt", args: [other.expr] }
  // The tagged side is always an integral value or NaN. Preserve all
  // fractions and infinities in the other operand, on either side of <.
  if (!fp) {
    const code = term({ kind: "call", name: "SpUtf16NumberRank", args: [tagged] }, "rank")
    return leftIsFloat ? compare(op, float, code) : compare(op, code, float)
  }
  return term({
    kind: "call",
    name: "SpUtf16FpRel",
    args: [float.expr, tagged, { kind: "int", value: op === "==" ? 0 : leftIsFloat ? -1 : 1 }, { kind: "bool", value: op !== "<" }],
  })
}

/** Convert a binary64 operand at the operation that consumes its index. */
export const floatUtf16Arguments = (name: string, args: readonly Term[]): readonly IrExpr[] | undefined => {
  const selected = utf16OperatedPositions(name)
  if (selected === undefined || !args.some((arg) => arg.form === "rank")) return undefined
  if (args.some((arg, i) => arg.form === "rank" && !selected.indices.includes(i))) return undefined
  return args.map(({ expr, form }) => {
    if (form !== "rank") return expr
    if (selected.kind === "key") return { kind: "call", name: "SpUtf16FpKey", args: [expr] }
    if (selected.kind === "code") return { kind: "call", name: "SpUtf16FpCharCode", args: [expr] }
    return {
      kind: "call",
      name: "SpUtf16FpPosition",
      args: [expr, { kind: "bool", value: selected.kind === "last" }],
    }
  })
}

export const UTF16_FLOAT_PRELUDE = {
  SpUtf16FpRel: {
    deps: ["SpUtf16Number"],
    code: `predicate SpUtf16FpRel(n: fp64, code: SpUtf16Number, direction: int, equality: bool) {
  if n.IsNaN || !code.SpUtf16Int? then false else
  var ordering := if !n.IsFinite then (if n.IsNegative then -1 else 1) else
    var i := fp64.ToInt(n);
    if i < code.utf16Value then -1 else if code.utf16Value < i then 1
    else if fp64.Equal(n, fp64.Truncate(n)) then 0 else if n.IsNegative then -1 else 1;
  if ordering == 0 then equality else ordering == direction
}`,
  },
  SpUtf16FpPosition: {
    deps: [],
    // The sentinels lie strictly outside the ECMAScript string length limit.
    // The string operation applies its own clamp or relative-index rule.
    code: `function SpUtf16FpPosition(n: fp64, nanAtEnd: bool): int {
  if n.IsNaN then (if nanAtEnd then 9007199254740992 else 0)
  else if n.IsFinite then fp64.ToInt(n)
  else if n.IsNegative then -9007199254740992 else 9007199254740992
}`,
  },
  SpUtf16FpKey: {
    deps: [],
    code: `function SpUtf16FpKey(n: fp64): int {
  if n.IsFinite && fp64.Equal(n, fp64.Truncate(n)) then fp64.ToInt(n) else -1
}`,
  },
  SpUtf16FpCharCode: {
    deps: [],
    code: "function SpUtf16FpCharCode(n: fp64): int { if n.IsFinite then fp64.ToInt(n) else 0 }",
  },
} as const
