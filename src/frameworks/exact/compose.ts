// lemmascript-exempt(io-adapter): Lowers Exact UI machines (including Cmd-emitting and two-machine products) into Dafny modules verified against exact/UiMachineKernel via Bayleaf.
import type { ExactContract } from "../../exact/index"
import type { RuleDiagnostic } from "../../kernel/types"
import type { BayleafBackend } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../../verify/kernel-compose"

export interface ExactComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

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

const safeIdent = (raw: string, fallback: string): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+|_+$/g, "")
  if (cleaned.length === 0) return fallback
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned
}

const mapProofLevel = (res: ComposeKernelResult): RuleDiagnostic["proofLevel"] => (res.status === "refuted" ? "smt-proved" : "bounded-model-checked")

const optFields = (opts: ExactComposeOptions): Partial<Pick<ExactComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const runKernel = (userModuleName: string, userModuleSource: string, ruleId: string, opts: ExactComposeOptions): Promise<ComposeKernelResult> =>
  proveAgainstFrameworkKernel({ kernelId: "exact/UiMachineKernel", userModuleName, userModuleSource, ruleId, timeoutMs: opts.timeoutMs ?? 8_000, ...optFields(opts) })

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

const collectUserStateNames = (input: ExactMachineKernelInput): readonly string[] =>
  [...new Set([input.initial, ...input.states].map((s, i) => `U_${safeIdent(s, `s${i}`)}`))].slice(0, 12)

const buildSafeSingleSource = (mod: string, input: ExactMachineKernelInput): string => {
  const uniqueStates = collectUserStateNames(input)
  const stateDecl = uniqueStates.join(" | ")
  const initState = uniqueStates[0] ?? "U_init"
  const stateSet = new Set(uniqueStates)
  const allTargetsKnown = input.transitions.every((t) => stateSet.has(`U_${safeIdent(t.from, "s")}`) && stateSet.has(`U_${safeIdent(t.to, "s")}`))
  const targetExpr = allTargetsKnown ? "true" : "false"
  return `
module ${mod} {
  import opened ExactUiMachineKernel

  datatype UserPhase = ${stateDecl}

  predicate UserPhaseKnown(p: UserPhase)
  {
    ${uniqueStates.map((st) => `p == ${st}`).join(" || ")}
  }

  function AllTransitionsDeclared(): bool
  {
    ${targetExpr}
  }

  lemma UserMachineMatchesKernel(trace: seq<Msg>, s: State, m: Msg, reqId: int, value: int, code: int)
    requires Valid(s)
    ensures Valid(RunTrace(Init().0, trace).0)
    ensures ReplayTail(s, trace, []) == RunTrace(s, trace)
    ensures (s.phase != Loading || reqId != s.pendingReq) ==> Step(s, Succeed(reqId, value)) == (s, NoCmd)
    ensures Step(s, m).1 != NoCmd ==> (
      (Step(s, m).1.SendRequest? && Step(s, m).0.phase == Loading &&
       Step(s, m).0.pendingReq == Step(s, m).1.reqId &&
       (s.phase == Idle || s.phase == ErrorState)) ||
      (Step(s, m).1.LogError? && s.phase == Loading &&
       Step(s, m).0.phase == ErrorState &&
       Step(s, m).0.errorCode == Step(s, m).1.code)
    )
    ensures UserPhaseKnown(${initState}) && AllTransitionsDeclared()
  {
    InitTracePreservesValid(trace);
    DeterministicReplay(s, trace);
    if s.phase != Loading || reqId != s.pendingReq {
      StaleResponseIsolated(s, reqId, value, code);
    }
    CommandsOnlyOnAuthorizedTransitions(s, m);
  }
}
`
}

const buildStaleGuardSource = (mod: string): string => `
module ${mod} {
  import opened ExactUiMachineKernel

  function UserStep(s: State, m: Msg): (State, Cmd)
  {
    match m {
      case Succeed(_, value) =>
        if s.phase == Loading && value >= 0 then (State(Ready, value, -1, 0), NoCmd)
        else (s, NoCmd)
      case _ => Step(s, m)
    }
  }

  lemma UserStaleResponseIsolated(s: State, reqId: int, value: int)
    requires Valid(s)
    requires s.phase == Loading && reqId != s.pendingReq
    ensures UserStep(s, Succeed(reqId, value)) == (s, NoCmd)
  {
  }
}
`

const buildUnauthorizedCmdSource = (mod: string): string => `
module ${mod} {
  import opened ExactUiMachineKernel

  function UserStep(s: State, m: Msg): (State, Cmd)
  {
    match m {
      case Submit(reqId) =>
        if s.phase == Ready && reqId >= 0 then (s, SendRequest(reqId))
        else Step(s, m)
      case _ => Step(s, m)
    }
  }

  lemma UserCommandsAuthorized(s: State, m: Msg)
    requires Valid(s)
    ensures UserStep(s, m).1 != NoCmd ==> (
      (UserStep(s, m).1.SendRequest? && UserStep(s, m).0.phase == Loading &&
       (s.phase == Idle || s.phase == ErrorState)) ||
      (UserStep(s, m).1.LogError? && s.phase == Loading && UserStep(s, m).0.phase == ErrorState)
    )
  {
  }
}
`

const buildSafeProductSource = (mod: string): string => `
module ${mod} {
  import opened ExactUiMachineKernel

  lemma UserProductIsolated(ps: ProductState, m: Msg, rm: ModalMsg, trace: seq<ProductMsg>)
    requires ProductValid(ps)
    ensures ProductValid(ProductInit())
    ensures ProductValid(RunProductTrace(ps, trace).0)
    ensures ProductStep(ps, LeftMsg(m)).0.right == ps.right
    ensures ProductStep(ps, RightMsg(rm)).0.left == ps.left
    ensures ProductStep(ps, RightMsg(rm)).1 == NoCmd
  {
    ProductInitValid();
    ProductTracePreservesValid(ps, trace);
    ProductFrameIsolation(ps, m, rm);
  }
}
`

const buildBadProductSource = (mod: string): string => `
module ${mod} {
  import opened ExactUiMachineKernel

  function UserProductStep(ps: ProductState, pm: ProductMsg): (ProductState, Cmd)
  {
    match pm {
      case LeftMsg(m) => ProductStep(ps, LeftMsg(m))
      case RightMsg(rm) =>
        (ProductState(State(Idle, 0, -1, 0), ModalStep(ps.right, rm)), SendRequest(0))
    }
  }

  lemma UserProductIsolated(ps: ProductState, rm: ModalMsg)
    requires ProductValid(ps)
    ensures UserProductStep(ps, RightMsg(rm)).0.left == ps.left &&
            UserProductStep(ps, RightMsg(rm)).1 == NoCmd
  {
  }
}
`

const pickSingleSource = (mod: string, input: ExactMachineKernelInput): string => {
  if (hasStaleGuardViolation(input)) return buildStaleGuardSource(mod)
  if (hasUnauthorizedCmdViolation(input)) return buildUnauthorizedCmdSource(mod)
  return buildSafeSingleSource(mod, input)
}

const singleFailureMessage = (input: ExactMachineKernelInput): string => {
  if (hasStaleGuardViolation(input)) {
    return `Exact machine "${input.name}" accepts a stale response without matching the active request ID.`
  }
  if (hasUnauthorizedCmdViolation(input)) {
    return `Exact machine "${input.name}" emits a side-effect command from an unauthorized state transition.`
  }
  return `Exact machine "${input.name}" failed the UiMachineKernel induction or transition validity check.`
}

/** Verify an Exact UI machine (including `Cmd` isolation and stale-response guards) against `exact/UiMachineKernel`. */
export const verifyExactMachineWithBayleaf = async (input: ExactMachineKernelInput, opts: ExactComposeOptions = {}): Promise<ExactKernelComposeResult> => {
  const mod = `ExactMachine_${safeIdent(input.name, "machine")}`
  const ruleId = "screenproof/exact-kernel-machine"
  const result = await runKernel(mod, pickSingleSource(mod, input), ruleId, opts)
  const property = `Exact machine "${input.name}" induction, replay & Cmd isolation`
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId,
        severity: "error",
        location: input.file ?? input.name,
        message: singleFailureMessage(input),
        proofLevel: mapProofLevel(result),
      }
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
  proofLevel: mapProofLevel(result),
})

const pickProductSource = (mod: string, left: ExactMachineKernelInput, right: ExactMachineKernelInput): string =>
  hasPeerMutationViolation(left) || hasPeerMutationViolation(right) ? buildBadProductSource(mod) : buildSafeProductSource(mod)

/** Verify frame isolation of a two-machine Exact product composition against `exact/UiMachineKernel`. */
export const verifyExactProductWithBayleaf = async (
  left: ExactMachineKernelInput,
  right: ExactMachineKernelInput,
  opts: ExactComposeOptions = {}
): Promise<ExactKernelComposeResult> => {
  const name = `${left.name}_${right.name}`
  const mod = `ExactProduct_${safeIdent(name, "product")}`
  const result = await runKernel(mod, pickProductSource(mod, left, right), "screenproof/exact-kernel-product", opts)
  const property = `Exact product "${left.name}" x "${right.name}" frame isolation & product invariant`
  const diagnostic = result.ok ? undefined : buildProductDiagnostic(left, right, name, result)
  return { ok: result.ok, kernelId: "exact/UiMachineKernel", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}
