import type { AnalysisInput, AnalysisReport } from "../../kernel/analysis"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import type { Identifier } from "../../lang/ts"
import { decideKernel } from "../kernel-decision"
import type { DataflowProgram } from "../ts-dataflow"
import { deepReactHost, setMembershipChanges, setRegistrations } from "../deep/react-tree/host"
import { lowerMembershipCycle } from "../deep/react-tree/store-composition"
import { findComponents, functionValue, heapAlloc, typedInput, writeName } from "./bindings"
import { findPathWitness } from "./evidence"
import { executeStatements } from "./execute"
import { commit, unmount } from "./lifecycle"
import { atom, createState, fork, gap, line, loc, opaque, ReactExplorationLimit, UNDEFINED, type Frame, type RunState, type Runtime, type Value } from "./model"
import { ownerFunction, sourceNodes, subscriptionSites, subscriptionSources, type SubscriptionSite, type SubscriptionSource } from "./subscription-sources"
import { hasOpaque, valueKey } from "./values"

const RULE = "react/strict-mode-idempotency"
const location = (n: Parameters<typeof line>[0]) => n.getSourceFile().fileName.replace(/^\//, "") + ":" + line(n)
const members = (state: RunState, captured: ReadonlySet<string>) =>
  new Map([...setRegistrations(state)].flatMap(([set, values]) => (captured.has(set) ? values.map((v) => [set + ":" + valueKey(v), v] as const) : [])))

const captures = async (rt: Runtime, state: RunState, frame: Frame, site: SubscriptionSite, receiver: Value) => {
  const { program } = rt
  const { ts } = program
  const receiverId = await program.symbolId(site.receiver)
  const projected = new Map<string, { readonly name: Identifier; readonly fields: Set<string>; open: boolean }>()
  for (const node of sourceNodes(program, site.setup, false)) {
    if (!ts.isIdentifier(node)) continue
    const binding = (await program.symbolOf(node))?.valueDeclaration
    if (!binding || ownerFunction(program, binding) !== site.component.fn) continue
    const id = await program.symbolId(node)
    if (!id || id === receiverId) continue
    const entry = projected.get(id) ?? { name: node, fields: new Set<string>(), open: false }
    const parent = node.parent
    if (ts.isPropertyAccessExpression(parent) && parent.expression === node && ts.isIfStatement(parent.parent) && parent.parent.expression === parent)
      entry.fields.add(parent.name.text)
    else entry.open = true
    projected.set(id, entry)
  }
  await writeName(rt, state, frame, site.receiver, receiver)
  const guardFields = new Map<string, ReadonlySet<string>>()
  for (const [id, entry] of projected) {
    const scope = "effect capture " + entry.name.text
    const value =
      entry.fields.size && !entry.open
        ? heapAlloc(
            state,
            "object",
            [...entry.fields].map((field) => [field, atom(`${id}.${field}`, scope + "." + field + " is truthy", "input", "boolean")])
          )
        : await typedInput(rt, entry.name, id, scope, "input")
    if (value.kind === "heap") guardFields.set(value.id, entry.fields)
    await writeName(rt, state, frame, entry.name, value)
  }
  return guardFields
}

interface CycleResult {
  readonly proposition: string
  readonly inventory: readonly number[]
  readonly witness: string
  readonly registered: boolean
}
const projectCycle = async (rt: Runtime, seed: RunState, site: SubscriptionSite, frame: Frame): Promise<readonly CycleResult[] | string> => {
  const { setup, hook } = site
  const captured = new Set(setRegistrations(seed).keys())
  const base = members(seed, captured)
  const baseCut = seed.events?.length ?? 0
  const collectionCells = new Set([...seed.env, ...seed.heap].flatMap(([address, value]) => (value.kind === "heap" && captured.has(value.id) ? [address] : [])))
  const replaced = (state: RunState) =>
    state.events?.slice(baseCut).some((event) => event.kind === "write" && collectionCells.has(event.address) && valueKey(event.before) !== valueKey(event.value))
  const initialTasks = seed.deferred.length
  seed.effects = [{ node: hook, slot: loc(hook), callback: functionValue(seed, setup, frame), deps: [], frame, role: "effect", timing: site.timing }]
  const results: CycleResult[] = []
  const stages = { args: [], output: UNDEFINED }
  for (const mount of await commit(rt, seed, stages)) {
    if (mount.kind !== "done" || mount.state.gaps.size) return "The selected effect setup did not lower completely."
    const first = members(mount.state, captured)
    const firstCut = mount.state.events?.length ?? 0
    for (const reset of await unmount(rt, fork(mount.state), mount.value)) {
      if (reset.kind !== "done" || reset.state.gaps.size) return "The Strict Mode cleanup did not lower completely."
      const afterReset = members(reset.state, captured)
      const resetCut = reset.state.events?.length ?? 0
      for (const remount of await commit(rt, reset.state, stages)) {
        if (remount.kind !== "done" || remount.state.gaps.size) return "The replayed effect setup did not lower completely."
        const second = members(remount.state, captured)
        const secondCut = remount.state.events?.length ?? 0
        for (const end of await unmount(rt, fork(remount.state), remount.value)) {
          if (end.kind !== "done" || end.state.gaps.size) return "The final effect cleanup did not lower completely."
          if (replaced(end.state)) return "The effect replaces a captured registration collection."
          if (end.state.deferred.length !== initialTasks) return "The effect schedules operations beyond this synchronous lifecycle projection."
          const facts = [...end.state.choices.values()]
          const witness = findPathWitness(facts)
          if (!witness || facts.some((fact) => hasOpaque(fact.test))) return "The projected effect guard cannot be replayed."
          const inventory = [base, first, afterReset, second, members(end.state, captured)]
          const cuts = [baseCut, firstCut, resetCut, secondCut, end.state.events?.length ?? 0]
          const cleanup = [...mount.value.installed.values(), ...remount.value.installed.values()].map((value) => value.cleanup)
          const proposition = lowerMembershipCycle(end.state, cuts, inventory, cleanup)
          if (!proposition) return "A cleanup handle has an unsupported value."
          results.push({
            proposition,
            inventory: inventory.map((s) => s.size),
            witness: witness.inputs,
            registered: setMembershipChanges(end.state, baseCut, firstCut).some((step) => step.op === "add" && [...captured].some((id) => step.key.startsWith(id + ":"))),
          })
        }
      }
    }
  }
  return results
}

const checkSource = async (
  base: Runtime,
  site: SubscriptionSite,
  source: SubscriptionSource,
  input: AnalysisInput,
  path: string
): Promise<{ claim?: ReceiptClaim; finding?: ReceiptFinding; boundary: TrustBoundaryItem } | undefined> => {
  const receiverSource = location(source.implementation),
    subject = path + ":" + line(site.acquisition)
  const initial = createState()
  initial.events = []
  initial.work = { remaining: 150_000, signal: input.signal }
  const factoryFrame = { id: initial.nextId++, fn: source.factory, outer: base.global }
  const componentFrame = { id: initial.nextId++, fn: site.component.fn, outer: base.global }
  const assumptions =
    "React commits the selected effect. The receiver has the unchanged method from " +
    receiverSource +
    ", and the captured collections start as initialized by " +
    location(source.factory) +
    ". " +
    (source.origin
      ? "A source call at " + location(source.origin) + " can supply this factory implementation. Cache reuse and later writes leave receiver provenance open. "
      : "The declared receiver type admits this factory. Other structurally compatible implementations remain open. ") +
    "This projection executes the captured initializers, setup, cleanup, replay and final cleanup. A direct captured field guard is split by truthiness. The remaining constructor, other effects and subscriber dispatch are outside it."
  const boundary = {
    surface: RULE + " at " + subject,
    reason: assumptions,
    mitigation: "Include concrete receiver initialization and concurrent effects to verify a broader schedule.",
  }
  const incomplete = (reason: string): { boundary: TrustBoundaryItem; finding: ReceiptFinding } => ({
    boundary: { ...boundary, reason: assumptions + " Incomplete projection: " + reason },
    finding: {
      code: RULE,
      location: subject,
      severity: "inconclusive",
      level: "unverified",
      message: "Conditional cleanup model for " + receiverSource + " is incomplete. " + reason,
    },
  })
  const outcomes = await executeStatements(base, initial, factoryFrame, source.initializers)
  const loaded = outcomes[0]
  if (outcomes.length !== 1 || loaded?.kind !== "done") return incomplete("The captured collection has no single initializer state.")
  if (!setRegistrations(loaded.state).size) return
  if (loaded.state.gaps.size) return incomplete("The factory initializer contains unresolved operations.")
  const method = functionValue(loaded.state, source.implementation, factoryFrame)
  const receiver = heapAlloc(loaded.state, "object", [[site.member, method]])
  const guardFields = await captures(base, loaded.state, componentFrame, site, receiver)
  if (loaded.state.gaps.size) return incomplete("A captured effect binding could not be lowered.")
  const adapter: Runtime["adapter"] = {
    ...deepReactHost,
    member(rt, state, object, key, node) {
      const keys = object.kind === "heap" ? guardFields.get(object.id) : undefined
      if ((keys && !keys.has(key)) || (object.kind === "heap" && object.id === receiver.id && key !== site.member)) {
        gap(state, node, "A read extends beyond the projected receiver or effect guard.")
        return opaque(state, node)
      }
      return deepReactHost.member?.(rt, state, object, key, node)
    },
  }
  let cycles: Awaited<ReturnType<typeof projectCycle>>
  try {
    cycles = await projectCycle({ ...base, adapter }, loaded.state, site, componentFrame)
  } catch (error) {
    if (!(error instanceof ReactExplorationLimit)) throw error
    return incomplete(error.message)
  }
  if (typeof cycles === "string") return incomplete(cycles)
  if (!cycles.some((cycle) => cycle.registered)) return
  const receipts = []
  const provedProjection = new Set<string>()
  for (const cycle of cycles) {
    if (input.signal?.aborted) return incomplete("The subscription proof was interrupted.")
    if (provedProjection.has(cycle.proposition)) continue
    const decision = await decideKernel({
      source: subject + ":" + site.hook.getText() + ":" + receiverSource + ":" + source.implementation.getText() + ":" + source.initializers.map((st) => st.getText()).join("\n"),
      kernelId: "react/ExternalStore",
      ruleId: RULE,
      proposition: cycle.proposition,
      timeoutMs: input.timeoutMs,
      cache: input.cache,
      signal: input.signal,
    })
    if (decision.status === "inconclusive") return incomplete(decision.reason)
    if (decision.status === "violated") {
      return {
        boundary,
        finding: {
          code: RULE,
          location: subject,
          severity: "warning",
          level: "smt-proved",
          message: "When the receiver uses " + receiverSource + ", this effect leaves a callback registered after cleanup.",
          counterexample: "Active callbacks (before, mount, cleanup, replay, unmount): " + cycle.inventory.join(" → ") + (cycle.witness ? ". " + cycle.witness : "."),
          receipt: decision.receipt,
        },
      }
    }
    provedProjection.add(cycle.proposition)
    receipts.push(decision.receipt)
  }
  return {
    boundary,
    claim: {
      ruleId: RULE,
      file: path,
      line: line(site.acquisition),
      subject: subject + " with " + receiverSource,
      property: "For this receiver and initial membership, both effect cleanups release newly registered callbacks.",
      level: "smt-proved",
      detail: assumptions,
      receipts,
      bounds: [{ dimension: "effect setups", max: 2, min: 2 }],
    },
  }
}

export const checkSubscriptionProjections = async (program: DataflowProgram, files: readonly { readonly path: string }[], input: AnalysisInput): Promise<AnalysisReport> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  for (const { path } of files) {
    if (input.signal?.aborted) break
    if (input.onlyFiles && !input.onlyFiles.has(path)) continue
    const file = program.getSourceFile(path)
    if (!file) continue
    for (const component of await findComponents(program, file)) {
      const runtime: Runtime = { program, component, global: { id: 0 }, adapter: deepReactHost, options: { signal: input.signal }, scopeIds: new WeakMap() }
      const sites = await subscriptionSites(runtime)
      for (const site of sites)
        for (const candidate of await subscriptionSources(runtime, site)) {
          const checked = await checkSource(runtime, site, candidate, input, path)
          if (!checked) continue
          trustBoundary.push(checked.boundary)
          if (checked.claim) proved.push(checked.claim)
          if (checked.finding) findings.push(checked.finding)
        }
    }
  }
  return { findings, proved, trustBoundary, coveredRuleIds: new Set(trustBoundary.length ? [RULE] : []) }
}
