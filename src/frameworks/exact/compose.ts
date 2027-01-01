// Lowers Exact UI machines (including Cmd-emitting and two-machine products) into Dafny modules verified against exact/UiMachineKernel via Bayleaf.
import type { ExactContract } from "../../exact/index"
import type { RuleDiagnostic } from "../../kernel/types"
import type { ComposeKernelResult, KernelId } from "../../verify/kernel-compose"
import { mapComposeProofLevel, runFrameworkKernel, safeDafnyIdent, type FrameworkComposeOptions } from "../compose-helpers"
export { extractExactMachinesFromSource } from "./extract"

export type ExactComposeOptions = FrameworkComposeOptions

export interface ExactTransitionInput {
  readonly id: string
  readonly from: string
  readonly to: string
  readonly event: string
  readonly emitsCmd?: boolean
  readonly guardMatchesPending?: boolean
  readonly authorized?: boolean
  readonly mutatesPeer?: boolean
}

export interface ExactMachineKernelInput {
  readonly name: string
  readonly states: readonly string[]
  readonly initial: string
  readonly errorStates?: readonly string[]
  readonly transitions: readonly ExactTransitionInput[]
  readonly bypassesStaleGuard?: boolean
  readonly emitsUnauthorizedCmd?: boolean
  readonly mutatesPeerState?: boolean
  readonly file?: string
}

export interface ExactKernelComposeResult {
  readonly ok: boolean
  readonly kernelId: KernelId
  readonly property: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
}

const runKernel = (userModuleName: string, userModuleSource: string, ruleId: string, opts: ExactComposeOptions): Promise<ComposeKernelResult> =>
  runFrameworkKernel("exact/UiMachineKernel", userModuleName, userModuleSource, ruleId, opts)

/** Convert a parsed Exact `0.x` `.contract` into a kernel-verification input descriptor. */
export const exactContractToKernelInput = (contract: ExactContract, file?: string): ExactMachineKernelInput => ({
  name: contract.name,
  states: contract.nodes.map((n) => n.id),
  initial: contract.initial,
  errorStates: contract.errorStates,
  transitions: contract.transitions.map((t) => ({
    id: t.id,
    from: t.from,
    to: t.to,
    event: t.event,
    ...(t.actionKey !== undefined ? { emitsCmd: true, authorized: true } : {}),
  })),
  ...(file !== undefined ? { file } : {}),
})

const hasStaleGuardViolation = (input: ExactMachineKernelInput): boolean => input.bypassesStaleGuard === true || input.transitions.some((t) => t.guardMatchesPending === false)

const hasUnauthorizedCmdViolation = (input: ExactMachineKernelInput): boolean =>
  input.emitsUnauthorizedCmd === true || input.transitions.some((t) => t.emitsCmd === true && t.authorized === false)

const hasPeerMutationViolation = (input: ExactMachineKernelInput): boolean => input.mutatesPeerState === true || input.transitions.some((t) => t.mutatesPeer === true)

const hasUndeclaredTarget = (input: ExactMachineKernelInput): ExactTransitionInput | undefined => {
  const declared = new Set([input.initial, ...input.states])
  return input.transitions.find((t) => !declared.has(t.from) || !declared.has(t.to))
}

const findNondetPair = (input: ExactMachineKernelInput): readonly [string, string] | undefined => {
  const targets = new Map<string, string>()
  for (const t of input.transitions) {
    const k = `${t.from}\0${t.event}`
    const prev = targets.get(k)
    if (prev !== undefined && prev !== t.to) return [t.from, t.event]
    targets.set(k, t.to)
  }
  return undefined
}

interface UniqueSymTable {
  readonly map: ReadonlyMap<string, string>
  readonly all: readonly string[]
}

const buildSymTable = (prefix: string, items: readonly string[], limit: number): UniqueSymTable => {
  const map = new Map<string, string>()
  const used = new Set<string>()
  const all: string[] = []
  for (let i = 0; i < items.length && all.length < limit; i += 1) {
    const raw = items[i] ?? ""
    if (map.has(raw)) continue
    let sym = `${prefix}${safeDafnyIdent(raw, `s${i}`)}`
    let suffix = 1
    while (used.has(sym)) {
      sym = `${prefix}${safeDafnyIdent(raw, `s${i}`)}_${suffix}`
      suffix += 1
    }
    used.add(sym)
    map.set(raw, sym)
    all.push(sym)
  }
  return { map, all }
}

interface LoweredMachineDecls {
  readonly initSym: string
  readonly decls: string
  readonly hasStaleFlag: boolean
  readonly hasUnauthFlag: boolean
  readonly hasPeerFlag: boolean
}

const buildBoolPairPredicate = (name: string, phaseType: string, evType: string, pairs: readonly string[], defaultVal: boolean): string => {
  const body = pairs.length === 0 ? `    ${defaultVal}` : pairs.map((cond) => `    if ${cond} then ${!defaultVal}`).join("\n") + `\n    else ${defaultVal}`
  return `  predicate ${name}(s: ${phaseType}, e: ${evType})\n  {\n${body}\n  }`
}

const MAX_EXACT_STATES = 16
const MAX_EXACT_EVENTS = 18
const MAX_EXACT_TRANSITIONS = 48

const collectRawEvents = (input: ExactMachineKernelInput): string[] => {
  const rawEvents = input.transitions.map((t) => t.event)
  if (input.bypassesStaleGuard === true && !input.transitions.some((t) => t.guardMatchesPending === false)) rawEvents.push("__stale_bypass__")
  if (input.emitsUnauthorizedCmd === true && !input.transitions.some((t) => t.emitsCmd === true && t.authorized === false)) rawEvents.push("__unauthorized_cmd__")
  if (input.mutatesPeerState === true && !input.transitions.some((t) => t.mutatesPeer === true)) rawEvents.push("__peer_mutation__")
  if (rawEvents.length === 0) rawEvents.push("NOOP")
  return rawEvents
}

const findExactLimitError = (input: ExactMachineKernelInput): string | undefined => {
  const uniqueStates = new Set([input.initial, ...input.states, ...input.transitions.flatMap((t) => [t.from, t.to])])
  const uniqueEvents = new Set(collectRawEvents(input))
  const parts: string[] = []
  if (uniqueStates.size > MAX_EXACT_STATES) parts.push(`${uniqueStates.size} states > ${MAX_EXACT_STATES}`)
  if (uniqueEvents.size > MAX_EXACT_EVENTS) parts.push(`${uniqueEvents.size} events > ${MAX_EXACT_EVENTS}`)
  if (input.transitions.length > MAX_EXACT_TRANSITIONS) parts.push(`${input.transitions.length} transitions > ${MAX_EXACT_TRANSITIONS}`)
  return parts.length > 0 ? parts.join(", ") : undefined
}

const makeLimitExceededResult = (ruleId: string, property: string, location: string, name: string, reasonDetail: string): ExactKernelComposeResult => {
  const reason = `Exact machine "${name}" exceeds solver verification limits (${reasonDetail}); refusing to truncate.`
  return {
    ok: false,
    kernelId: "exact/UiMachineKernel",
    property,
    result: {
      ok: false,
      status: "unknown",
      level: "unverified",
      kernelId: "exact/UiMachineKernel",
      kernelModule: "ExactUiMachineKernel",
      members: [],
      failedMembers: [],
      reason,
      durationMs: 0,
    },
    diagnostic: { ruleId, severity: "inconclusive", location, message: reason, proofLevel: "static-ir-proved" },
  }
}

const lowerMachineDecls = (input: ExactMachineKernelInput, pPrefix = "U_", ePrefix = "UE_", suffix = ""): LoweredMachineDecls => {
  const declaredRaw = [input.initial, ...input.states]
  const declaredSet = new Set(declaredRaw)
  const extraRaw = input.transitions.flatMap((t) => [t.from, t.to]).filter((s) => !declaredSet.has(s))
  const stateTable = buildSymTable(pPrefix, [...declaredRaw, ...extraRaw], MAX_EXACT_STATES)
  const declaredSyms = [...new Set(declaredRaw.map((s) => stateTable.map.get(s)).filter((s): s is string => s !== undefined))]
  const rawEvents = collectRawEvents(input)
  const needStaleEv = rawEvents.includes("__stale_bypass__")
  const needUnauthEv = rawEvents.includes("__unauthorized_cmd__")
  const needPeerEv = rawEvents.includes("__peer_mutation__")
  const evTable = buildSymTable(ePrefix, rawEvents, MAX_EXACT_EVENTS)

  const initSym = stateTable.map.get(input.initial) ?? stateTable.all[0] ?? `${pPrefix}init`
  const pType = `UserPhase${suffix}`
  const eType = `UserEvent${suffix}`
  const stepLines: string[] = []
  const emitsPairs: string[] = []
  const unauthPairs: string[] = []
  const stalePairs: string[] = []
  const peerPairs: string[] = []
  const nondetPairs: string[] = []
  const seenTargets = new Map<string, string>()

  for (const t of input.transitions) {
    const fSym = stateTable.map.get(t.from)
    const tSym = stateTable.map.get(t.to)
    const evSym = evTable.map.get(t.event)
    if (fSym === undefined || tSym === undefined || evSym === undefined) continue
    const key = `${fSym}\0${evSym}`
    const cond = `s == ${fSym} && e == ${evSym}`
    const prevTo = seenTargets.get(key)
    if (prevTo === undefined) {
      seenTargets.set(key, tSym)
      if (fSym !== tSym) stepLines.push(`    if ${cond} then ${tSym}`)
    } else if (prevTo !== tSym) {
      nondetPairs.push(cond)
    }
    if (t.emitsCmd === true) emitsPairs.push(cond)
    if (t.emitsCmd === true && t.authorized === false) unauthPairs.push(cond)
    if (t.guardMatchesPending === false) stalePairs.push(cond)
    if (t.mutatesPeer === true) peerPairs.push(cond)
  }

  if (needUnauthEv) {
    const evSym = evTable.map.get("__unauthorized_cmd__")
    if (evSym !== undefined) {
      emitsPairs.push(`s == ${initSym} && e == ${evSym}`)
      unauthPairs.push(`s == ${initSym} && e == ${evSym}`)
    }
  }
  if (needStaleEv) {
    const staleSym = evTable.map.get("__stale_bypass__")
    if (staleSym !== undefined) stalePairs.push(`s == ${initSym} && e == ${staleSym}`)
  }
  if (needPeerEv) {
    const peerSym = evTable.map.get("__peer_mutation__")
    if (peerSym !== undefined) peerPairs.push(`s == ${initSym} && e == ${peerSym}`)
  }

  const stepBody =
    stepLines.length === 0
      ? "    s"
      : stepLines
          .map((l) => l.replace(/^ {4}if /, "    else if "))
          .join("\n")
          .replace(/^ {4}else if /, "    if ") + "\n    else s"
  const authPairs = emitsPairs.filter((c) => !unauthPairs.includes(c))
  const authBody = authPairs.length === 0 ? "    false" : authPairs.map((c) => `    if ${c} then true`).join("\n") + "\n    else false"
  const emitsBody = emitsPairs.length === 0 ? "    false" : emitsPairs.map((c) => `    if ${c} then true`).join("\n") + "\n    else false"

  const decls = `  datatype ${pType} = ${stateTable.all.join(" | ")}
  datatype ${eType} = ${evTable.all.join(" | ")}
  predicate DeclaredPhase${suffix}(p: ${pType}) { ${declaredSyms.map((s) => `p == ${s}`).join(" || ")} }
  function UserStep${suffix}(s: ${pType}, e: ${eType}): ${pType}
  {
${stepBody}
  }
  predicate EmitsCmd${suffix}(s: ${pType}, e: ${eType})
  {
${emitsBody}
  }
  predicate AuthorizedCmd${suffix}(s: ${pType}, e: ${eType})
  {
${authBody}
  }
${buildBoolPairPredicate(`GuardsPendingReq${suffix}`, pType, eType, stalePairs, true)}
${buildBoolPairPredicate(`MutatesPeer${suffix}`, pType, eType, peerPairs, false)}
${buildBoolPairPredicate(`NondetTransition${suffix}`, pType, eType, nondetPairs, false)}`

  return { initSym, decls, hasStaleFlag: stalePairs.length > 0, hasUnauthFlag: unauthPairs.length > 0, hasPeerFlag: peerPairs.length > 0 }
}

const buildSingleSource = (mod: string, input: ExactMachineKernelInput): string => {
  const m = lowerMachineDecls(input)
  const kernelStep = m.hasStaleFlag
    ? `  function UserKernelStep(s: State, msg: Msg): (State, Cmd)
  {
    match msg {
      case Succeed(_, value) => if s.phase == Loading && value >= 0 then (State(Ready, value, -1, 0), NoCmd) else (s, NoCmd)
      case _ => Step(s, msg)
    }
  }`
    : m.hasUnauthFlag
      ? `  function UserKernelStep(s: State, msg: Msg): (State, Cmd)
  {
    match msg {
      case Submit(reqId) => if s.phase == Ready && reqId >= 0 then (s, SendRequest(reqId)) else Step(s, msg)
      case _ => Step(s, msg)
    }
  }`
      : `  function UserKernelStep(s: State, msg: Msg): (State, Cmd) { Step(s, msg) }`
  return `module ${mod} {
  import opened ExactUiMachineKernel
${m.decls}
  function RunUserTrace(p: UserPhase, evs: seq<UserEvent>): UserPhase
    decreases |evs|
  { if |evs| == 0 then p else RunUserTrace(UserStep(p, evs[0]), evs[1..]) }
  function UserReplayTail(p: UserPhase, evs: seq<UserEvent>): UserPhase
    decreases |evs|
  { if |evs| == 0 then p else UserReplayTail(UserStep(p, evs[0]), evs[1..]) }
${kernelStep}
  lemma UserReplayDeterministic(p: UserPhase, evs: seq<UserEvent>)
    ensures UserReplayTail(p, evs) == RunUserTrace(p, evs)
    decreases |evs|
  { if |evs| > 0 { UserReplayDeterministic(UserStep(p, evs[0]), evs[1..]); } }
  lemma UserMachineMatchesKernel(trace: seq<Msg>, s: State, msg: Msg, reqId: int, value: int, code: int, uevs: seq<UserEvent>)
    requires Valid(s)
    ensures Valid(RunTrace(Init().0, trace).0)
    ensures ReplayTail(s, trace, []) == RunTrace(s, trace)
    ensures (s.phase != Loading || reqId != s.pendingReq) ==> UserKernelStep(s, Succeed(reqId, value)) == (s, NoCmd)
    ensures UserKernelStep(s, msg).1 != NoCmd ==> (
      (UserKernelStep(s, msg).1.SendRequest? && UserKernelStep(s, msg).0.phase == Loading &&
       UserKernelStep(s, msg).0.pendingReq == UserKernelStep(s, msg).1.reqId &&
       (s.phase == Idle || s.phase == ErrorState)) ||
      (UserKernelStep(s, msg).1.LogError? && s.phase == Loading &&
       UserKernelStep(s, msg).0.phase == ErrorState &&
       UserKernelStep(s, msg).0.errorCode == UserKernelStep(s, msg).1.code)
    )
    ensures DeclaredPhase(${m.initSym})
    ensures forall p: UserPhase, ev: UserEvent :: DeclaredPhase(p) ==> DeclaredPhase(UserStep(p, ev))
    ensures forall p: UserPhase, ev: UserEvent :: !NondetTransition(p, ev)
    ensures forall p: UserPhase, ev: UserEvent :: EmitsCmd(p, ev) ==> AuthorizedCmd(p, ev)
    ensures forall p: UserPhase, ev: UserEvent :: GuardsPendingReq(p, ev)
    ensures forall p: UserPhase, ev: UserEvent :: !MutatesPeer(p, ev)
    ensures UserReplayTail(${m.initSym}, uevs) == RunUserTrace(${m.initSym}, uevs)
  {
    InitTracePreservesValid(trace);
    DeterministicReplay(s, trace);
    if s.phase != Loading || reqId != s.pendingReq { StaleResponseIsolated(s, reqId, value, code); }
    CommandsOnlyOnAuthorizedTransitions(s, msg);
    UserReplayDeterministic(${m.initSym}, uevs);
  }
}`
}

const buildProductSource = (mod: string, left: ExactMachineKernelInput, right: ExactMachineKernelInput): string => {
  const l = lowerMachineDecls(left, "UL_", "ULE_", "L")
  const r = lowerMachineDecls(right, "UR_", "URE_", "R")
  const bad = l.hasPeerFlag || r.hasPeerFlag
  const prodStep = bad
    ? `  function UserProductStep(ps: ProductState, pm: ProductMsg): (ProductState, Cmd)
  {
    match pm {
      case LeftMsg(m) => ProductStep(ps, LeftMsg(m))
      case RightMsg(rm) => (ProductState(State(Idle, 0, -1, 0), ModalStep(ps.right, rm)), SendRequest(0))
    }
  }`
    : `  function UserProductStep(ps: ProductState, pm: ProductMsg): (ProductState, Cmd) { ProductStep(ps, pm) }`
  return `module ${mod} {
  import opened ExactUiMachineKernel
${l.decls}
${r.decls}
${prodStep}
  lemma UserProductIsolated(ps: ProductState, m: Msg, rm: ModalMsg, trace: seq<ProductMsg>)
    requires ProductValid(ps)
    ensures ProductValid(ProductInit())
    ensures ProductValid(RunProductTrace(ps, trace).0)
    ensures UserProductStep(ps, LeftMsg(m)).0.right == ps.right
    ensures UserProductStep(ps, RightMsg(rm)).0.left == ps.left
    ensures UserProductStep(ps, RightMsg(rm)).1 == NoCmd
    ensures forall p: UserPhaseL, ev: UserEventL :: !MutatesPeerL(p, ev)
    ensures forall p: UserPhaseR, ev: UserEventR :: !MutatesPeerR(p, ev)
    ensures forall p: UserPhaseL, ev: UserEventL :: DeclaredPhaseL(p) ==> DeclaredPhaseL(UserStepL(p, ev))
    ensures forall p: UserPhaseR, ev: UserEventR :: DeclaredPhaseR(p) ==> DeclaredPhaseR(UserStepR(p, ev))
  {
    ProductInitValid();
    ProductTracePreservesValid(ps, trace);
    ProductFrameIsolation(ps, m, rm);
  }
}`
}

const singleFailureMessage = (input: ExactMachineKernelInput): string => {
  if (hasStaleGuardViolation(input)) return `Exact machine "${input.name}" accepts a stale response without matching the active request ID.`
  if (hasUnauthorizedCmdViolation(input)) return `Exact machine "${input.name}" emits a side-effect command from an unauthorized state transition.`
  if (hasPeerMutationViolation(input)) return `Exact machine "${input.name}" violates frame isolation by mutating sibling peer state.`
  const badTarget = hasUndeclaredTarget(input)
  if (badTarget !== undefined) return `Exact machine "${input.name}" has transition "${badTarget.id}" referencing undeclared state "${badTarget.from}" -> "${badTarget.to}".`
  const nondet = findNondetPair(input)
  if (nondet !== undefined) return `Exact machine "${input.name}" has nondeterministic transitions for (${nondet[0]}, ${nondet[1]}).`
  return `Exact machine "${input.name}" failed the UiMachineKernel induction or transition validity check.`
}

/** Verify an Exact UI machine (including `Cmd` isolation and stale-response guards) against `exact/UiMachineKernel`. */
export const verifyExactMachineWithBayleaf = async (input: ExactMachineKernelInput, opts: ExactComposeOptions = {}): Promise<ExactKernelComposeResult> => {
  const mod = `ExactMachine_${safeDafnyIdent(input.name, "machine")}`
  const ruleId = "screenproof/exact-kernel-machine"
  const property = `Exact machine "${input.name}" induction, replay & Cmd isolation`
  const limitErr = findExactLimitError(input)
  if (limitErr !== undefined) return makeLimitExceededResult(ruleId, property, input.file ?? input.name, input.name, limitErr)
  const result = await runKernel(mod, buildSingleSource(mod, input), ruleId, opts)
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : { ruleId, severity: "error", location: input.file ?? input.name, message: singleFailureMessage(input), proofLevel: mapComposeProofLevel(result) }
  return { ok: result.ok, kernelId: "exact/UiMachineKernel", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

/** Verify a parsed Exact `0.x` `.contract` against `exact/UiMachineKernel`. */
export const verifyExactContractWithBayleaf = (contract: ExactContract, opts: ExactComposeOptions = {}, file?: string): Promise<ExactKernelComposeResult> =>
  verifyExactMachineWithBayleaf(exactContractToKernelInput(contract, file), opts)

const buildProductDiagnostic = (left: ExactMachineKernelInput, right: ExactMachineKernelInput, name: string, result: ComposeKernelResult): RuleDiagnostic => ({
  ruleId: "screenproof/exact-kernel-product",
  severity: "error",
  location: left.file ?? right.file ?? name,
  message: `Exact product "${left.name}" x "${right.name}" violates frame isolation: peer machine transition mutates sibling state or emits an unauthorized command.`,
  proofLevel: mapComposeProofLevel(result),
})

/** Verify frame isolation of a two-machine Exact product composition against `exact/UiMachineKernel`. */
export const verifyExactProductWithBayleaf = async (
  left: ExactMachineKernelInput,
  right: ExactMachineKernelInput,
  opts: ExactComposeOptions = {}
): Promise<ExactKernelComposeResult> => {
  const name = `${left.name}_${right.name}`
  const mod = `ExactProduct_${safeDafnyIdent(name, "product")}`
  const ruleId = "screenproof/exact-kernel-product"
  const property = `Exact product "${left.name}" x "${right.name}" frame isolation & product invariant`
  const leftErr = findExactLimitError(left)
  if (leftErr !== undefined) return makeLimitExceededResult(ruleId, property, left.file ?? right.file ?? name, left.name, leftErr)
  const rightErr = findExactLimitError(right)
  if (rightErr !== undefined) return makeLimitExceededResult(ruleId, property, right.file ?? left.file ?? name, right.name, rightErr)
  const result = await runKernel(mod, buildProductSource(mod, left, right), ruleId, opts)
  const diagnostic = result.ok ? undefined : buildProductDiagnostic(left, right, name, result)
  return { ok: result.ok, kernelId: "exact/UiMachineKernel", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}
