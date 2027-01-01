// Lower the guarded dispatch relation and actual reducer exits into kernel obligations.
import type { Primitive } from "../expo/source-values"
import { dafnyString, type FrameworkObligation } from "../expo/proof"
import { parseExactGuard } from "./guard-ir"
import type { ExactMachineKernelInput, ExactTransitionInput } from "./model"
import { emitExactTerm, evalExactTerm, parameterTypeGuard, termEq, termInput, termTruth, termsIn, truthTerm, type ExactParameter, type ExactTerm, type ScalarType } from "./terms"
import { encodeWitness, exactWitness, holds } from "./witness"

export const MAX_EXACT_STATES = 16
export const MAX_EXACT_EVENTS = 24
export const MAX_EXACT_TRANSITIONS = 100

interface Branch {
  readonly tx: ExactTransitionInput
  readonly guard: ExactTerm
  readonly auth?: ExactTerm
  readonly response?: NonNullable<ExactTransitionInput["response"]>
  readonly action: string
  readonly changed: boolean
}
export type LoweredExact = { readonly source: string; readonly obligations: readonly FrameworkObligation[] } | { readonly reason: string }

const knownTypes: readonly ScalarType[] = ["boolean", "string", "number", "bigint", "null", "undefined"]

const explicitGuard = (tx: ExactTransitionInput): ExactTerm | undefined => {
  if (tx.conditions !== undefined) return tx.conditions
  const guard = parseExactGuard(tx.guard)
  if (guard === undefined || tx.guard !== undefined) return guard
  const terms: ExactTerm[] = []
  if ((tx.hasAuthGuard === true || tx.authorized === true) && tx.authorized !== false) terms.push(termTruth(termInput("authorized")))
  if (tx.guardMatchesPending === true) terms.push(termEq(termInput("reqId"), termInput("pendingReq")))
  return terms.length === 0 ? truthTerm : { kind: "logic", op: "and", operands: terms }
}

const lowerBranch = (tx: ExactTransitionInput): Branch | undefined => {
  const guard = explicitGuard(tx)
  if (guard === undefined || tx.unextractable !== undefined || (tx.cmdKind === "custom" && tx.action === undefined)) return undefined
  const action = tx.action ?? (tx.emitsCmd === true ? tx.cmdKind : undefined) ?? ""
  if (tx.emitsCmd === true && action.length === 0 && tx.cmdKind !== "none") return undefined
  return {
    tx,
    guard,
    action,
    changed: tx.changed ?? tx.from !== tx.to,
    ...(action.length > 0 ? { auth: tx.authorization ?? termInput("authorized") } : {}),
    ...(tx.response !== undefined
      ? { response: tx.response }
      : tx.guardMatchesPending === undefined
        ? {}
        : { response: { request: termInput("reqId"), pending: termInput("pendingReq") } }),
  }
}

interface Binding {
  readonly vars: readonly ExactParameter[]
  readonly names: ReadonlyMap<string, string>
  readonly typed: readonly string[]
  readonly args: string
  readonly emit: (term: ExactTerm, predicate?: boolean) => string
}

const makeBinding = (branches: readonly Branch[], terms: readonly ExactTerm[]): Binding | undefined => {
  const sourceParams = new Map(branches.flatMap((branch) => (branch.tx.parameters ?? []).map((param) => [param.key, param] as const)))
  const fromSource = branches.some((branch) => branch.tx.parameters !== undefined)
  const variables = [...new Set(terms.flatMap(termsIn))]
  if (fromSource && variables.some((name) => !sourceParams.has(name))) return undefined
  const vars = variables.map(
    (name): ExactParameter =>
      sourceParams.get(name) ?? {
        key: name,
        label: name,
        types: name === "authorized" ? ["boolean"] : name === "reqId" || name === "pendingReq" ? ["string", "number", "bigint"] : knownTypes,
      }
  )
  const names = new Map(vars.map((param, index) => [param.key, `v${index}`]))
  const args = vars.map((param) => `${names.get(param.key)}: ExactScalar`).join(", ")
  const typed = vars.map((param) => `(${parameterTypeGuard(param, names.get(param.key)!)})`)
  return { vars, names, args, typed, emit: (term, predicate) => emitExactTerm(term, names, predicate) }
}

const exactOrderSupported = (term: ExactTerm, types: ReadonlyMap<string, ExactParameter>, source: boolean): boolean => {
  if (term.kind === "logic") return term.operands.every((child) => exactOrderSupported(child, types, source))
  if (term.kind === "not" || term.kind === "truth" || term.kind === "nullish") return exactOrderSupported(term.operand, types, source)
  if (term.kind !== "compare") return true
  if (!exactOrderSupported(term.left, types, source) || !exactOrderSupported(term.right, types, source)) return false
  if (term.op === "===" || term.op === "!==" || !source) return true
  const sorts = (v: ExactTerm): readonly string[] => (v.kind === "scalar" ? [typeof v.value] : v.kind === "input" ? (types.get(v.name)?.types ?? []) : ["boolean"])
  const a = sorts(term.left),
    b = sorts(term.right)
  return a.length === 1 && b.length === 1 && a[0] === b[0] && (a[0] === "number" || a[0] === "bigint")
}

const issues = (input: ExactMachineKernelInput): string | undefined => {
  if (input.extractionIssues?.[0] !== undefined) return input.extractionIssues[0]
  if (input.bypassesStaleGuard || input.emitsUnauthorizedCmd || input.mutatesPeerState) return "The Exact model uses a legacy violation flag without a transition or state update."
  if (input.states.length === 0) return "The Exact model declares no states."
  if (new Set(input.states).size !== input.states.length) return "The Exact model repeats a state declaration."
  if (new Set(input.transitions.map((tx) => tx.id)).size !== input.transitions.length) return "The Exact model repeats a transition id."
  if (
    new Set([...input.states, input.initial, ...input.transitions.flatMap((tx) => [tx.from, tx.to])]).size > MAX_EXACT_STATES ||
    new Set(input.transitions.map((tx) => tx.event)).size > MAX_EXACT_EVENTS ||
    input.transitions.length > MAX_EXACT_TRANSITIONS
  ) {
    return "The Exact model exceeds the state, event, or branch verification bound."
  }
  return undefined
}

const commandRecord = (branch: Branch): string => `ExactDispatch(${dafnyString(branch.tx.to)}, ${dafnyString(branch.action)}, ${branch.changed}, ${branch.tx.mutatesPeer === true})`
const returnRecord = (branch: Branch): string => `ExactDispatch(${dafnyString(branch.tx.from)}, "", false, false)`
const location = (input: ExactMachineKernelInput, branch: Branch): string => branch.tx.location ?? input.file ?? input.name

const branchTerms = (branch: Branch): ExactTerm[] => [
  branch.guard,
  ...(branch.auth === undefined ? [] : [branch.auth]),
  ...(branch.response === undefined ? [] : [branch.response.request, branch.response.pending]),
  ...(branch.tx.outputFields ?? []).map((field) => field.value),
  ...(branch.tx.request === undefined ? [] : [branch.tx.request.requested, branch.tx.request.previous, branch.tx.request.next]),
]

const equationHolds = (a: ExactTerm, b: ExactTerm, values: ReadonlyMap<string, Primitive>): boolean => evalExactTerm(a, values) === evalExactTerm(b, values)

const outputAllowed = (value: Primitive, domain: ExactParameter): boolean =>
  domain.literals !== undefined ? domain.literals.some((item) => Object.is(item, value)) : domain.types.includes((value === null ? "null" : typeof value) as ScalarType)

interface Part {
  readonly decls: string[]
  readonly obligations: FrameworkObligation[]
}
const makeWitness =
  (
    binding: Binding,
    branch: Branch,
    terms: readonly ExactTerm[],
    without: (input: ReadonlyMap<string, Primitive>) => boolean,
    peers: readonly string[] = []
  ): (() => string | undefined) =>
  () => {
    const assignment = exactWitness(binding.vars, terms, (values) => holds(branch.guard, values) && without(values))
    return assignment === undefined ? undefined : encodeWitness([branch.tx.id, ...peers], branch.tx.from, branch.tx.event, binding.vars, assignment)
  }

const machinePart = (input: ExactMachineKernelInput, suffix: string, product: boolean): Part | { reason: string } => {
  const invalid = issues(input)
  if (invalid !== undefined) return { reason: invalid }
  const states = `ModelStates${suffix}()`
  const init = `ModelInit${suffix}`
  const declared = new Set(input.states)
  const decls = [
    `  function ModelStates${suffix}(): set<string> { {${input.states.map(dafnyString).join(", ")}} }`,
    `  lemma ${init}() ensures InsideModel(${states}, ExactDispatch(${dafnyString(input.initial)}, "", false, false)) {}`,
  ]
  const initLocation = input.file ?? input.name
  const obligations: FrameworkObligation[] = [
    {
      member: init,
      location: initLocation,
      message: `The Exact initial state "${input.initial}" is undeclared.`,
      witness: JSON.stringify({ action: "initialize", target: input.initial, states: input.states }),
    },
  ]
  const branches = input.transitions.map(lowerBranch)
  for (let index = 0; index < branches.length; index += 1) {
    const branch = branches[index]
    const transition = input.transitions[index]!
    if (branch === undefined) return { reason: transition.unextractable ?? `Could not lower Exact transition "${transition.id}" with its guard and command.` }
    const terms = branchTerms(branch)
    const bindings = makeBinding([branch], terms)
    if (bindings === undefined || terms.some((term) => !exactOrderSupported(term, new Map(bindings.vars.map((p) => [p.key, p])), transition.parameters !== undefined))) {
      return { reason: `Exact transition "${transition.id}" uses an unsupported comparison or input.` }
    }
    const member = `ExactDispatch${suffix}_${index}`
    const functionName = `UserStepCmd${suffix}_${index}`
    const actualCall = `${functionName}(${[...bindings.names.values()].join(", ")})`
    const guard = bindings.emit(branch.guard)
    const requirements = bindings.typed.map((typed) => `    requires ${typed}`)
    const sourceInModel = `${dafnyString(transition.from)} in ${states}`
    const resultInModel = `InsideModel(${states}, ${actualCall})`
    const declaration = `  function ${functionName}(${bindings.args}): ExactDispatch
  { if ${guard} then ${commandRecord(branch)} else ${returnRecord(branch)} }`
    const add = (tag: string, expression: string, message: string, violation: (values: ReadonlyMap<string, Primitive>) => boolean) => {
      const name = `${member}${tag}`
      decls.push(`  lemma ${name}(${bindings.args})\n${requirements.join("\n")}\n    ensures (${guard}) ==> (${expression})\n  {}`)
      obligations.push({ member: name, location: location(input, branch), message, witness: makeWitness(bindings, branch, terms, violation) })
    }
    decls.push(declaration)
    add(
      "Model",
      `${sourceInModel} && ${resultInModel}`,
      `Exact transition "${transition.id}" (${transition.from} -> ${transition.to}) references an undeclared state.`,
      () => !declared.has(transition.from) || !declared.has(transition.to)
    )
    if (branch.auth !== undefined) {
      const auth = branch.auth
      add(
        "Command",
        `AuthorizedExactDispatch(${actualCall}, ${bindings.emit(auth)})`,
        `Exact transition "${transition.id}" emits "${branch.action}" without authorization.`,
        (values) => !holds(auth, values)
      )
    }
    if (transition.request !== undefined) {
      const { requested, previous, next } = transition.request
      add(
        "Request",
        `TracksExactRequest(${bindings.emit(requested, false)}, ${bindings.emit(previous, false)}, ${bindings.emit(next, false)})`,
        `Exact transition "${transition.id}" sends a request without recording its identity in an empty pending slot.`,
        (values) => evalExactTerm(requested, values) == null || evalExactTerm(previous, values) != null || !equationHolds(requested, next, values)
      )
    }
    if (branch.response !== undefined) {
      const { request, pending } = branch.response
      add(
        "Response",
        `FreshExactDispatch(${actualCall}, ${dafnyString(transition.from)}, ${bindings.emit(request, false)}, ${bindings.emit(pending, false)})`,
        `Exact transition "${transition.id}" applies a stale response.`,
        (values) => (branch.changed || branch.action !== "") && (evalExactTerm(pending, values) == null || !equationHolds(request, pending, values))
      )
    }
    if (product || transition.mutatesPeer === true) {
      add(
        "Frame",
        `ProductFrameUnchanged(${actualCall})`,
        `Exact transition "${transition.id}" violates frame isolation by mutating peer state.`,
        () => transition.mutatesPeer === true
      )
    }
    for (const [fieldIndex, field] of (transition.outputFields ?? []).entries()) {
      add(
        `Field${fieldIndex}`,
        parameterTypeGuard(field.domain, `(${bindings.emit(field.value, false)})`),
        `Exact transition "${transition.id}" writes "${field.name}" outside its declared type.`,
        (values) => !outputAllowed(evalExactTerm(field.value, values), field.domain)
      )
    }
  }
  if (input.semantics !== "reducer") {
    const relation = branches as Branch[]
    for (const [index, left] of relation.entries()) {
      for (const [j, right] of relation.entries()) {
        if (j <= index || right.tx.from !== left.tx.from || right.tx.event !== left.tx.event) continue
        if (right.tx.to === left.tx.to && right.action === left.action && right.changed === left.changed) continue
        const binding = makeBinding([left, right], [left.guard, right.guard])
        if (binding === undefined) return { reason: `Could not bind overlapping Exact dispatch for ${left.tx.event}.` }
        const name = `Deterministic${suffix}_${index}_${j}`
        decls.push(`  lemma ${name}(${binding.args})\n${binding.typed.map((typed) => `    requires ${typed}`).join("\n")}
    ensures (${binding.emit(left.guard)} && ${binding.emit(right.guard)}) ==> ${commandRecord(left)} == ${commandRecord(right)}
  {}`)
        obligations.push({
          member: name,
          location: location(input, left),
          message: `Exact transitions "${left.tx.id}" and "${right.tx.id}" give nondeterministic results for ${left.tx.event}.`,
          witness: makeWitness(binding, left, [left.guard, right.guard], (values) => holds(right.guard, values), [right.tx.id]),
        })
      }
    }
  }
  return { decls, obligations }
}

export const lowerExactSource = (module: string, left: ExactMachineKernelInput, right?: ExactMachineKernelInput): LoweredExact => {
  const a = machinePart(left, right === undefined ? "" : "L", right !== undefined)
  if ("reason" in a) return a
  const b = right === undefined ? undefined : machinePart(right, "R", true)
  if (b !== undefined && "reason" in b) return b
  return {
    source: `module ${module} {\n  import opened ExactUiMachineKernel\n${[...a.decls, ...(b?.decls ?? [])].join("\n")}\n}`,
    obligations: [...a.obligations, ...(b?.obligations ?? [])],
  }
}
