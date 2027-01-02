// State shared by the structured JavaScript control-flow lowering and the FP decision procedures.
import { opaqueEffects } from "./float-effects"
import { modelField } from "./float-property-store"
import type { JsPropertyKey } from "./float-symbols"
import { scalarInput, tupleShape } from "./float-domains"
import { snapshotObligation } from "./float-values"
import type { TsNode } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { all, any, choose, constOf, FALSE, literal, not, term, TRUE, ZERO, termIdentity, type Term } from "./float-terms"
import type { AutoProofOptions, AutoProofRuleId } from "./types"
import { collectionTypes, lengthDomain, typedArrayAnnotation, typedWidths } from "./float-types"
export { lengthDomain } from "./float-types"

export const THIS_CELL = "@this"
export type Fn = import("../../lang/ts").FunctionLikeDeclaration
type TsType = import("../../lang/ts").Type
export type RefKind = "array" | "map" | "record"
type Payload =
  | { readonly kind: "number" | "bool"; readonly scalar: Term }
  | { readonly kind: "string"; readonly length: Term; readonly key: string; readonly text?: string; readonly tag?: Term }
  | { readonly kind: "symbol"; readonly key?: symbol; readonly registryText?: Value }
  | { readonly kind: "ref"; readonly id: number }
  | import("./float-functions").Callable
  | { readonly kind: "settler"; readonly id: number; readonly token: number; readonly reject: boolean }
  | { readonly kind: "promise"; readonly id: number }
  | { readonly kind: "regex"; readonly source: string; readonly flags: string }
  | { readonly kind: "iterator"; readonly length: Term; readonly sample: Value; readonly snapshot?: Value }
  | import("./float-object-intrinsics").KnownObject
  | { readonly kind: "opaque"; readonly truth: Term; readonly reason: string }
  | { readonly kind: "nil" }

export type Value = Payload & { readonly reads?: readonly import("./float-demand").Origin[]; readonly nil: Term; readonly undef: Term }
export type ObjectState = {
  readonly kind: RefKind
  readonly namespace?: import("../../lang/ts").Symbol
  readonly classObject?: import("./float-classes").ClassObject
  classMembers?: ReadonlyMap<JsPropertyKey, import("./float-classes").ClassMember>
  classInvalidated?: boolean
  classOpenDispatch?: boolean
  classInitializing?: boolean
  classUnknownFields?: readonly Value[]
  readonly label: string
  readonly external: boolean
  readonly input: boolean
  readonly type?: TsType
  readonly additionalTypes?: readonly TsType[]
  readonly typedArrayLimit?: number
  readonly typedArrayKind?: string
  readonly dateValue?: number
  enumeration?: import("./float-enumeration").Enumeration
  live?: { id: number; epoch: number }
  readonly isSet?: boolean
  readonly tuple?: readonly TsType[]
  readonly element?: TsType
  readonly holes?: readonly number[]
  readonly slots?: { readonly end: number; readonly present: ReadonlySet<number> }
  readonly archived?: boolean
  openFields?: boolean
  getters?: ReadonlyMap<JsPropertyKey, Fn>
  computed?: readonly { key: Value; item: Value }[]
  view?: import("./float-array").View
  readonly sample?: Value
  readonly grouping?: { readonly source: number; readonly epoch: number; readonly callback: import("./float-functions").Callable }
  readonly fields: Map<JsPropertyKey, Value>
  readonly entries: Map<JsPropertyKey, { readonly key: Value; readonly present: Term; readonly value: Value }>
  readonly indexes: { readonly index: Term; readonly datum: Value }[]
  length?: Term
  dense: Term
  epoch: number
  written?: boolean
  cardinality?: Term
  mapCleared: boolean
  mapOrderKnown?: boolean
  readonly frozen?: boolean
}
export interface LoopFacts {
  accepted: readonly Term[]
  proved: boolean
}
export interface FlowState {
  jobs?: import("./float-promises").Queue
  readonly edits: import("./float-heap").HeapEdit[]
  readonly cells: import("./float-store").ForkStore<string, Value>
  readonly heap: import("./float-heap-store").FlowHeap
  readonly facts: Term[]
  readonly domains: import("./float-domain-history").DomainHistory
  readonly notes: string[]
  readonly gaps: Set<string>
  unresolvedImports?: ReadonlySet<string>
  readonly loopFacts: LoopFacts[]
  escapedFns: ReadonlySet<Fn>
  escapedRefs: ReadonlySet<number>
  readonly startupProjection?: ReadonlySet<string>
  /** True only if this state may be used to produce a reachable concrete witness. */
  concrete: boolean
  /** Used for loop ABA/callback barriers and when checking whether replay can repeat an iteration. */
  effects: number
  catchDepth: number
}

export type Completion = "next" | "return" | "throw" | "break" | "continue"
export interface Flow {
  readonly state: FlowState
  readonly completion: Completion
  readonly value?: Value
  readonly label?: string
}
export interface ExprFlow {
  readonly state: FlowState
  readonly value: Value
  readonly thrown?: true
}
export interface Obligation {
  readonly supportingEvidence?: readonly import("./float-solver").FpDecision[]
  readonly lookup?: import("./float-demand").Lookup
  readonly node: TsNode
  readonly code: AutoProofRuleId
  readonly state: FlowState
  readonly bad?: Term
  readonly unreachable?: true
  readonly branchGuard?: true
  readonly assertion?: true
  readonly pathOnly?: true
  readonly property: string
  readonly message: string
  readonly remediation: string
  readonly witness?: Readonly<Record<string, Term>>
  readonly why?: string
  readonly frame?: Fn
  readonly secondary?: boolean
  readonly callerOnly?: true
}
export type ObSpec = Omit<Obligation, "state" | "frame">
export type CallNode =
  | import("../../lang/ts").NewExpression
  | import("../../lang/ts").ComputedPropertyName
  | import("../../lang/ts").BinaryExpression
  | import("../../lang/ts").AwaitExpression
  | import("../../lang/ts").CallExpression
  | import("../../lang/ts").BindingElement
  | import("../../lang/ts").PropertyAccessExpression
  | import("../../lang/ts").ElementAccessExpression
export interface RecursiveEdge {
  readonly entry: FlowState
  readonly call: CallNode
  readonly from: Fn
  readonly to: Fn
  readonly state: FlowState
  readonly before: readonly Value[]
  readonly args: readonly Value[]
  readonly beforeLengths: readonly (Term | undefined)[]
  readonly afterLengths: readonly (Term | undefined)[]
  previous?: RecursiveEdge
  readonly receiver?: Value
  readonly sourceReceiver?: Value
  readonly scope?: import("./float-class-scope").ClassScope
  readonly sourceScope?: import("./float-class-scope").ClassScope
  readonly changedCapture: boolean
  readonly captured: ReadonlyMap<string, Value>
}
export interface Frame {
  readonly invocation?: CallNode
  readonly entry: FlowState
  readonly fn: Fn
  readonly params: readonly Value[]
  readonly lengths: readonly (Term | undefined)[]
  readonly stack: readonly Fn[]
  readonly depth: number
  readonly secondary: boolean
  readonly receiver?: Value
  readonly scope?: import("./float-class-scope").ClassScope
  readonly captured: ReadonlyMap<string, Value>
}

export { cloneFlow, emptyFlow, fork } from "./float-memory"
export const nullish = (v: Value): Term => term("or", v.nil, v.undef)
export const value = (p: Payload, nil = FALSE, undef = FALSE): Value => ({ ...p, nil, undef })
export const num = (a: number | Term): Value => value({ kind: "number", scalar: typeof a === "number" ? literal(a) : a })
export const bool = (a: boolean | Term): Value => value({ kind: "bool", scalar: typeof a === "boolean" ? literal(a) : a })
export const NULL = value({ kind: "nil" }, TRUE)
export const UNDEF = value({ kind: "nil" }, FALSE, TRUE)
export const OBJECT = value({ kind: "known-object" })
const textIds = new Map<string, number>()
export const textValue = (s: string): Value => {
  const id = textIds.get(s) ?? textIds.size
  textIds.set(s, id)
  return value({ kind: "string", text: s, length: literal(s.length), key: JSON.stringify(s), tag: literal(id) })
}
export const lengthsOf = (v: Value, s: FlowState): Term | undefined => (v.kind === "string" ? v.length : v.kind === "ref" ? s.heap.get(v.id)?.length : undefined)

export const truthOf = (v: Value): Term => {
  let b: Term
  switch (v.kind) {
    case "number":
      b = term("truth", v.scalar)
      break
    case "bool":
      b = v.scalar
      break
    case "string":
      b = term("gt", v.length, ZERO)
      break
    case "nil":
      b = FALSE
      break
    case "opaque":
      b = v.truth
      break
    default:
      b = TRUE
  }
  return all([not(nullish(v)), b])
}

export const toNumber = (v: Value): Term | undefined => {
  let n: Term
  switch (v.kind) {
    case "number":
      n = v.scalar
      break
    case "bool":
      n = choose(v.scalar, literal(1), ZERO)
      break
    case "string":
      if (v.text === undefined) return undefined
      n = literal(Number(v.text))
      break
    case "nil":
      n = ZERO
      break
    default:
      return undefined
  }
  if (constOf(v.undef) !== false) n = choose(v.undef, literal(NaN), n)
  if (constOf(v.nil) !== false) n = choose(v.nil, ZERO, n)
  return n
}

const payloadEq = (a: Value, b: Value, sameValue: boolean): Term | undefined => {
  if (a.kind === "opaque" || b.kind === "opaque") return a === b ? (sameValue ? TRUE : undefined) : undefined
  if (a.kind !== b.kind) return FALSE
  if (a.kind === "known-object" && b.kind === "known-object" && a.intrinsic && b.intrinsic) return literal(a.intrinsic === b.intrinsic)
  if (a.kind === "number" && b.kind === "number") return term(sameValue ? "same" : "eq", a.scalar, b.scalar)
  if (a.kind === "bool" && b.kind === "bool") return term("same", a.scalar, b.scalar)
  if (a.kind === "string" && b.kind === "string") {
    if (a.text !== undefined && b.text !== undefined) return literal(a.text === b.text)
    if (a === b || (a.key === b.key && a.tag === b.tag && a.length === b.length)) return TRUE
    if (a.text === "" || b.text === "") return term("zero", (a.text === "" ? b : a).length)
    if (a.tag !== undefined && b.tag !== undefined) {
      return all([term("eq", a.length, b.length), any([term("zero", a.length), term("same", a.tag, b.tag)])])
    }
    return undefined
  }
  if (a.kind === "settler" && b.kind === "settler") return literal(a.token === b.token && a.reject === b.reject)
  if (a.kind === "promise" && b.kind === "promise") return literal(a.id === b.id)
  if (a.kind === "ref" && b.kind === "ref") return literal(a.id === b.id)
  if (a.kind === "symbol" && b.kind === "symbol") {
    if (a.key !== undefined && b.key !== undefined) return literal(a.key === b.key)
    if (a === b) return TRUE
    if (a.registryText && b.registryText) return equalValues(a.registryText, b.registryText)
    return undefined
  }
  if (a.kind === "fn" && b.kind === "fn") return literal(a.fn === b.fn && a.allocation === b.allocation)
  return a.kind === "nil" ? FALSE : undefined
}

export const equalValues = (a: Value, b: Value, mode: "strict" | "loose" | "same" | "map" = "strict"): Term | undefined => {
  const nonNull = [not(nullish(a)), not(nullish(b))]
  const nilEq = mode === "loose" ? term("and", nullish(a), nullish(b)) : any([all([a.nil, b.nil]), all([a.undef, b.undef])])
  if (a.kind === "nil" || b.kind === "nil") return nilEq
  let p = payloadEq(a, b, mode === "same")
  if (mode === "map" && a.kind === "number" && b.kind === "number") p = any([p!, all([term("nan", a.scalar), term("nan", b.scalar)])])
  if (mode === "loose" && a.kind !== b.kind) {
    const an = toNumber(a),
      bn = toNumber(b)
    if (an !== undefined && bn !== undefined) p = term("eq", an, bn)
    else if (!(a.kind === "symbol" && bn !== undefined) && !(b.kind === "symbol" && an !== undefined)) return undefined
  }
  return p === undefined ? undefined : any([nilEq, all([...nonNull, p])])
}

import { mergeOrigins } from "./float-demand"
export const selectValue = (guard: Term, yes: Value, no: Value): Value | undefined => mergeOrigins(guard, yes, no, selectPayload(guard, yes, no))
const selectPayload = (guard: Term, yes: Value, no: Value): Value | undefined => {
  const c = constOf(guard)
  if (c === true || yes === no) return yes
  if (c === false) return no
  const nil = choose(guard, yes.nil, no.nil)
  const undef = choose(guard, yes.undef, no.undef)
  if ((yes.kind === "number" || yes.kind === "bool") && no.kind === yes.kind) {
    return value({ kind: yes.kind, scalar: choose(guard, yes.scalar, no.scalar) }, nil, undef)
  }
  if (yes.kind === "nil") return value(no, nil, undef)
  if (no.kind === "nil") return value(yes, nil, undef)
  if (yes.kind === "ref" && no.kind === "ref" && yes.id === no.id) return value({ kind: "ref", id: yes.id }, nil, undef)
  if (yes.kind === "symbol" && no.kind === "symbol") return value(yes.key !== undefined && yes.key === no.key ? yes : { kind: "symbol" }, nil, undef)
  if (yes.kind === "string" && no.kind === "string") {
    const tag = yes.tag !== undefined && no.tag !== undefined ? choose(guard, yes.tag, no.tag) : undefined
    return value(
      { kind: "string", length: choose(guard, yes.length, no.length), key: `select:${termIdentity(guard)}:${yes.key}:${no.key}`, ...(tag !== undefined ? { tag } : {}) },
      nil,
      undef
    )
  }
  return undefined
}

export const STEP_LIMIT = 18_000
export class FloatModel {
  readonly prog: DataflowProgram
  readonly opts: AutoProofOptions
  readonly obligations: Obligation[] = []
  readonly safetyLoops: import("./float-loop").Induction[] = []
  readonly recursion: RecursiveEdge[] = []
  readonly roots = new Set<Fn>()
  readonly runtimeInputs = new WeakSet<Value>()
  readonly runtimeCheck: boolean
  replayingInput = false
  replayStarted = false
  compareInput?: (node: TsNode, op: string, a: Value, b: Value, result: Value, caller?: CallNode) => void
  readonly incompleteSites = new WeakSet<TsNode>()
  readonly classGaps = new Map<import("../../lang/ts").ClassLikeDeclaration, string>()
  readonly entered = new WeakSet<TsNode>()
  readonly directHelpers = new Set<Fn>()
  readonly reachedCalls = new Set<CallNode>()
  readonly inlinedEdges = new Set<RecursiveEdge>()
  readonly closedRecursion = new Set<Fn>()
  loopCount = 0
  readonly callbacks = new Map<Fn, readonly Fn[]>()
  readonly enclosing = new Map<Fn, Fn>()
  readonly callEdges = new Map<Fn, Set<Fn>>()
  readonly writes = new Map<Fn, ReadonlySet<string>>()
  readonly sharedBindings = new Set<string>()
  readonly ambient = new WeakMap<Value, Term>()
  readonly moduleCells = new Map<string, Value>()
  nextPromise = 0
  nextValue = 0
  nextRef = 0
  steps = 0
  compactPaths = false
  exhausted = false
  hasClasses = false
  hasCommonJs = false

  constructor(
    prog: DataflowProgram,
    opts: AutoProofOptions,
    runtimeCheck = false,
    readonly reachabilityFiles?: ReadonlySet<import("../ast-utils").TsSourceFile>
  ) {
    this.runtimeCheck = runtimeCheck
    this.prog = prog
    this.opts = opts
  }
  get ts(): DataflowProgram["ts"] {
    return this.prog.ts
  }
  fresh(label: string, sort: Term["sort"], input: boolean): Term {
    return { kind: "symbol", sort, id: `spv_${this.nextValue++}`, label, input }
  }
  unknown(reason: string, input = false): Value {
    return value(
      { kind: "opaque", truth: this.fresh(`${reason} truthy`, "Bool", input), reason },
      this.fresh(`${reason} is null`, "Bool", input),
      this.fresh(`${reason} is undefined`, "Bool", input)
    )
  }
  allocate(s: FlowState, kind: RefKind, label: string, props: Partial<ObjectState> = {}): Value {
    const id = this.nextRef++
    s.heap.set(id, {
      kind,
      label,
      external: false,
      input: false,
      fields: new Map(),
      entries: new Map(),
      indexes: [],
      dense: TRUE,
      epoch: 0,
      mapCleared: false,
      ...props,
    })
    return value({ kind: "ref", id })
  }

  async fromAnnotation(s: FlowState, type: TsType, annotation: import("../../lang/ts").TypeNode | undefined, label: string, input: boolean, optional = false): Promise<Value> {
    if (annotation !== undefined && (type.flags & this.ts.TypeFlags.Any) !== 0) {
      const members = this.ts.isUnionTypeNode(annotation) ? annotation.types : [annotation]
      const variants = members.filter((t) => t.kind !== this.ts.SyntaxKind.UndefinedKeyword && !(this.ts.isLiteralTypeNode(t) && t.literal.kind === this.ts.SyntaxKind.NullKeyword))
      const intrinsic = variants.length === 1 ? await typedArrayAnnotation(this.prog, variants[0]!) : undefined
      if (intrinsic !== undefined) {
        const available = Math.floor(Number.MAX_SAFE_INTEGER / typedWidths[intrinsic]!)
        const length = this.fresh(`${label}.length`, "Float64", input)
        const element = intrinsic.startsWith("Big") ? await this.prog.checker.getBigIntType() : await this.prog.checker.getNumberType()
        const nil = members.some((t) => this.ts.isLiteralTypeNode(t) && t.literal.kind === this.ts.SyntaxKind.NullKeyword) ? this.fresh(`${label} is null`, "Bool", input) : FALSE
        const undef = optional || members.some((t) => t.kind === this.ts.SyntaxKind.UndefinedKeyword) ? this.fresh(`${label} is undefined`, "Bool", input) : FALSE
        s.domains.push(lengthDomain(length, available), not(term("and", nil, undef)))
        return value(this.allocate(s, "array", label, { length, external: input, input, element, typedArrayLimit: available, typedArrayKind: intrinsic }), nil, undef)
      }
    }
    return await this.fromType(s, type, label, input)
  }
  async fromType(s: FlowState, t: TsType, label: string, input: boolean, depth = 0): Promise<Value> {
    if (depth > 3) return this.unknown(label)
    const { ts } = this
    const alternatives = t.isUnion() ? t.types : [t]
    const nilPossible = (this.runtimeCheck && input) || alternatives.some((p) => (p.flags & ts.TypeFlags.Null) !== 0)
    const undefPossible = (this.runtimeCheck && input) || alternatives.some((p) => (p.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) !== 0)
    const present = alternatives.filter((p) => (p.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void)) === 0)
    const nil = nilPossible ? this.fresh(`${label} is null`, "Bool", input) : FALSE
    const undef = undefPossible ? this.fresh(`${label} is undefined`, "Bool", input) : FALSE
    if (nilPossible && undefPossible) s.domains.push(not(term("and", nil, undef)))
    if (present.length === 0) {
      s.domains.push(any([nil, undef]))
      return value({ kind: "nil" }, nil, undef)
    }
    const first = present[0]!
    if (!(this.runtimeCheck && input) && present.every((member) => (member.flags & ts.TypeFlags.ESSymbolLike) !== 0)) return value({ kind: "symbol" }, nil, undef)
    const declared = await scalarInput(this, s, present, label, input)
    if (declared) {
      const v = value(declared, nil, undef)
      if (input && this.runtimeCheck) this.runtimeInputs.add(v)
      return v
    }
    if (present.length !== 1 || (first.flags & ts.TypeFlags.Object) === 0) return this.unknown(label)
    if ((await first.getCallSignatures()).length > 0) return value({ kind: "known-object", callable: true }, nil, undef)
    const { checker } = this.prog
    const name = first.getSymbol()?.getName() ?? ""
    if ((await checker.isArrayType(first)) || (await checker.isTupleType(first)) || collectionTypes.has(name) || Object.hasOwn(typedWidths, name)) {
      const shape = this.runtimeCheck ? undefined : await tupleShape(this, first)
      const length = shape?.exact !== undefined ? literal(shape.exact) : this.fresh(`${label}.length`, "Float64", input)
      if (shape !== undefined) {
        s.domains.push(term("ge", length, literal(shape.minimum)))
        if (shape.maximum !== undefined) s.domains.push(term("le", length, literal(shape.maximum)))
      }
      const width = typedWidths[name]
      const typedArrayLimit = width === undefined ? undefined : Math.floor(Number.MAX_SAFE_INTEGER / width)
      s.domains.push(lengthDomain(length, typedArrayLimit))
      const numericIndex = await checker.getIndexTypeOfType(first, ts.IndexKind.Number)
      const ptr = this.allocate(s, "array", label, {
        length,
        external: input,
        input,
        type: first,
        ...(shape ? { tuple: shape.elements } : {}),
        ...(numericIndex !== undefined ? { element: numericIndex } : {}),
        ...(typedArrayLimit !== undefined ? { typedArrayLimit, typedArrayKind: name } : {}),
      })
      return value(ptr, nil, undef)
    }
    if (name === "Map" || name === "ReadonlyMap" || name === "Set" || name === "ReadonlySet") {
      const isSet = name === "Set" || name === "ReadonlySet"
      const elt = (await checker.getTypeArguments(first))[isSet ? 0 : 1]
      return value(this.allocate(s, "map", label, { isSet, external: input, input, type: first, ...(elt === undefined ? {} : { element: elt }) }), nil, undef)
    }
    // Generic and empty mapped types can include arrays and functions.
    if (!(await first.getProperties()).length && !(await checker.getIndexInfosOfType(first)).length && !(await first.getConstructSignatures()).length)
      return value(this.unknown(label), nil, undef)
    const record = value(this.allocate(s, "record", label, { external: input, input, type: first }), nil, undef)
    if (this.runtimeCheck && input) this.runtimeInputs.add(record)
    return record
  }
  async getField(s: FlowState, id: number, field: JsPropertyKey): Promise<Value> {
    return await modelField(this, s, id, field)
  }
  offer(s: FlowState, spec: ObSpec, frame?: Frame): void {
    if (frame?.secondary && spec.unreachable === true && !this.directHelpers.has(frame.fn)) return
    if (this.opts.enabledRuleIds !== undefined && !this.opts.enabledRuleIds.has(spec.code)) return
    // Preserve the transfer, including calls back into the selected files.
    // In a reachability-only run neither loopDemand nor reportFloatProgram
    // consumes a foreign guard snapshot. Numeric caller obligations and
    // termination dependents use their original, wider collection below.
    if (this.reachabilityFiles && !this.reachabilityFiles.has(spec.node.getSourceFile())) return
    this.obligations.push({
      ...spec,
      state: snapshotObligation(s),
      ...(frame !== undefined ? { frame: frame.fn, secondary: frame.secondary } : {}),
    })
  }
  async opaqueEffects(s: FlowState, reason: string, callbacks: readonly Value[], allowWitness: boolean, reachableOnly = false): Promise<void> {
    if (this.replayingInput) s.gaps.add("replay reached an unmodelled effect: " + reason)
    await opaqueEffects(this, s, reason, callbacks, allowWitness, reachableOnly)
  }
  // Reserve capacity for later statements as the tree of concrete prefixes grows.
  get pathLimit(): number {
    if (!this.compactPaths) return 16
    const spent = this.steps / STEP_LIMIT
    return spent < 0.2 ? 16 : spent < 0.4 ? 4 : spent < 0.6 ? 2 : 1
  }
  canStep(s: FlowState): boolean {
    this.steps++
    if (this.steps <= STEP_LIMIT && !this.opts.signal?.aborted) return true
    this.exhausted = true
    s.gaps.add(this.opts.signal?.aborted ? "analysis was cancelled" : "control-flow state budget exhausted")
    return false
  }
}

export { concreteValue, symbolCell } from "./float-values"
