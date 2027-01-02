import { exactIntegerText } from "./exact-integer"
import type { Node } from "../../../lang/ts"
import { concrete, isKind, LIFECYCLE, NAN, scalar, type GuardBranchMeta, type Model, type State, type Value } from "./model"
import { and, any, constant, isNaN, not, printNumber, type Num } from "./numeric"

const bits = new DataView(new ArrayBuffer(8))
export const jsnum = (value: number): string => {
  if (Number.isNaN(value)) return "JsNaN"
  if (!Number.isFinite(value)) return value < 0 ? "NegInf" : "PosInf"
  if (Object.is(value, -0)) return "NegZero"
  bits.setFloat64(0, value)
  const binary = bits.getBigUint64(0)
  const exponent = Number((binary >> 52n) & 0x7ffn)
  const significand = (binary & 0xfffffffffffffn) + (exponent === 0 ? 0n : 1n << 52n)
  return `Finite(${value < 0}, ${significand}, ${(exponent === 0 ? 1 : exponent) - 1075})`
}
export const codeUnits = (str: string): number[] => Array.from({ length: str.length }, (_, i) => str.charCodeAt(i))
export const sequence = <T>(values: readonly T[], project: (v: T) => string | number): string => `[${values.map(project).join(", ")}]`

export const observePrecision = (model: Model, state: State, node: Node, n: Num): void => {
  if (n.exactInteger === undefined || n.literal === undefined) return
  if (state.precision.has(n)) return
  state.precision.add(n)
  const exact = n.exactInteger
  const rounded = n.literal
  const represented = Number.isFinite(rounded) && Number.isInteger(rounded) ? BigInt(rounded) : 0n
  model.emit(state, {
    kind: "ground",
    rule: NAN,
    site: model.location(node),
    subject: "integer conversion",
    property: "The integer conversion preserves the exact input value on this reachable path.",
    violation: "This conversion changes an integer when JavaScript rounds it to binary64.",
    proposition: `PreciseInteger(${exact}, ${jsnum(rounded)}, ${represented})`,
    evidence: { model: "binary64 integer conversion", exact: String(exact), rounded: printNumber(rounded), represented: String(represented) },
    replay: async () =>
      Object.is(n.eval(new Map()), rounded) && (!Number.isFinite(rounded) || BigInt(rounded) !== exact)
        ? { integer: String(exact), binary64: printNumber(rounded), represented: String(represented) }
        : undefined,
  })
}

export const observeNumber = (model: Model, state: State, node: Node, value: Value): void => {
  if (!model.enabled.has(NAN) || !isKind(value, "number")) return
  const n = value.term
  observePrecision(model, state, node, n)
  const sources = [...new Set([n, ...n.dependencies])].filter((term) => (state.guards.get(term)?.length ?? 0) > 0)
  if (sources.length === 0) return
  const byBranch = new Map<string, { readonly branchId: number; readonly side: "then" | "else"; readonly sources: Set<Num> }>()
  const sites = []
  for (const term of sources) {
    for (const rec of state.guards.get(term) ?? []) {
      sites.push(rec.site)
      const key = `${rec.branchId}:${rec.side}`
      const entry = byBranch.get(key) ?? { branchId: rec.branchId, side: rec.side, sources: new Set<Num>() }
      entry.sources.add(term)
      byBranch.set(key, entry)
    }
  }
  const branches: GuardBranchMeta[] = [...byBranch.values()].map((b) => ({ branchId: b.branchId, side: b.side, sources: [...b.sources] }))
  const guardMeta = { sources, branches, pathAtoms: state.pathAtoms, valueTerm: n }
  const subject = {
    rule: NAN as typeof NAN,
    site: model.location(node),
    subject: "guarded numeric use",
    property: "No NaN in a guarded operand bypasses the relational guard to reach a NaN outcome avoided by the sibling branch.",
    violation: "A NaN value in a guarded operand can pass the relational guard and reach this use.",
    evidence: { model: "IEEE-754 guard and continuation", guards: sites, continuation: state.path.smt, value: n.smt },
    guardMeta,
  }
  if (n.literal !== undefined)
    model.emit(state, {
      ...subject,
      kind: "ground",
      proposition: `GuardRejectsNaN(${jsnum(n.literal)})`,
      replay: async () => (Number.isNaN(n.literal) && sources.some((s) => Number.isNaN(s.literal)) ? { value: "NaN", path: state.path.smt } : undefined),
    })
  else
    model.emit(state, {
      ...subject,
      kind: "symbolic",
      condition: not(and(any(sources.map(isNaN)), isNaN(n))),
      replay: async (w) => (Number.isNaN(n.eval(w)) && sources.some((s) => Number.isNaN(s.eval(w))) ? { value: "NaN", path: state.path.smt } : undefined),
    })
}

export const weakAccess = (model: Model, state: State, node: Node, value: Value, optional: boolean): void => {
  const missing = isKind(value, "weak-missing") ? value : undefined
  const present = isKind(value, "ref") ? value.weak : undefined
  const read = missing ?? present
  if (read === undefined) return
  const strong = present?.strong ?? false
  model.emit(state, {
    kind: "ground",
    rule: LIFECYCLE,
    site: model.location(node),
    subject: "weak target use",
    property: "Every explored use of the weak result either handles collection or has a strong target.",
    violation: "A later job can collect the target, and this use of deref() requires the object.",
    proposition: `ValidWeakUse(WeakRefState(${read.pinTurn}, ${read.turn}, ${strong}, ${missing !== undefined}), ${!optional})`,
    evidence: {
      model: "WeakRef keep-during-job and collection choices",
      target: missing?.target ?? (isKind(value, "ref") ? value.id : undefined),
      readTurn: read.turn,
      lastPin: read.pinTurn,
      strong,
      trace: [...state.trace],
      optional,
    },
    replay: async () =>
      missing !== undefined && !optional && missing.turn > missing.pinTurn
        ? { collected: missing.target, beforeRead: missing.turn, nativeMissingValue: String(undefined) }
        : undefined,
  })
}

export const resourceAccess = (model: Model, state: State, node: Node, value: Value): void => {
  if (!isKind(value, "ref")) return
  const resource = state.heap.get(value.id)?.resource
  if (resource === undefined) return
  const disposed = [...state.heap].flatMap(([id, entry]) => (entry.resource?.disposed ? [id] : []))
  model.emit(state, {
    kind: "ground",
    rule: LIFECYCLE,
    site: model.location(node),
    subject: "resource lifetime",
    property: "The resource is still live when used on this path.",
    violation: "This access can use a resource after its using scope discharged the disposer.",
    proposition: `ResourceAlive({${disposed.join(", ")}}, ${value.id})`,
    evidence: { model: "using resource identity and lexical lifetime", target: value.id, registeredAt: resource.site, disposed, trace: [...state.trace] },
    replay: async () => (resource.disposed ? { target: value.id, disposerAlreadyCalled: true } : undefined),
  })
}

export const numericLiteral = (text: string): Num => {
  const clean = text.replaceAll("_", "")
  const value = Number(clean)
  if (!Number.isInteger(value) && Number.isFinite(value)) return constant<number>(value)
  const exactInteger = exactIntegerText(clean, "Number")
  return Number.isSafeInteger(value) || exactInteger === undefined ? constant<number>(value) : { ...constant<number>(value), exactInteger }
}

export const getKey = (value: Value): string | symbol | undefined => {
  if (!concrete(value)) return undefined
  const s = scalar(value)
  return typeof s === "symbol" ? s : String(s)
}
