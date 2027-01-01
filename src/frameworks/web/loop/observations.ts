import type { BrowserRun } from "./explore"
import { CAUSE, DRIFT, RACE, REJECT, STARVE, dfySeq, dfyString, type Projection, type Site } from "./model"
import { checkClock } from "./time"
import type { Access } from "./vm"

export interface Obligation extends Projection {
  readonly violationExpected: boolean
  readonly runs: readonly BrowserRun[]
}

const integerSequence = (values: readonly number[]): string => dfySeq(values.map(String))

export const digestRun = (run: BrowserRun): string =>
  JSON.stringify([
    run.selection,
    run.clocks,
    run.incomplete,
    run.host.loop.ledger,
    run.host.loop.transitions,
    run.host.loop.rejections,
    run.host.loop.checkpoints,
    run.host.vm.accesses,
    run.host.vm.clockChecks,
    run.host.observers.resizeChecks,
    run.host.effects,
    run.host.events.protectedRoots,
    run.host.dom.clickChecks,
  ])

export const replayData = (run: BrowserRun): Readonly<Record<string, unknown>> => ({
  document: run.host.scene.plan.path,
  choices: run.selection,
  inputs: JSON.parse(run.inputs) as unknown,
  clocks: run.clocks,
  trace: run.host.loop.transitions,
})

const pathTo = (run: BrowserRun, origin: number, destination: number): number[] | undefined => {
  const stack: readonly number[][] = [[destination]]
  const todo = [...stack]
  const visited = new Set<number>()
  while (todo.length > 0) {
    const path = todo.pop()!
    const current = path.at(-1)!
    if (current === origin) return path.toReversed()
    if (current < 0 || visited.has(current)) continue
    visited.add(current)
    const row = run.host.loop.ledger[current]
    if (row !== undefined) todo.push([...path, row.registrar], [...path, row.settler])
  }
  return undefined
}

const considerCausality = (run: BrowserRun, rows: Obligation[]): void => {
  const { effects, events, loop } = run.host
  for (const root of events.protectedRoots) {
    // Retain the reachable ancestor slice of every effect (and the policy
    // root); unrelated tasks cannot change reachability in that slice.
    const relation = (effectsToCheck: readonly number[]): { readonly proposition: string; readonly graph: readonly unknown[] } => {
      const present = new Set<number>()
      const pending = [root.cause, ...effectsToCheck]
      while (pending.length > 0) {
        const id = pending.pop()!
        if (id < 0 || present.has(id)) continue
        present.add(id)
        const node = loop.ledger[id]!
        pending.push(node.registrar, node.settler)
      }
      const ids = [...present].sort((a, b) => a - b)
      const dense = new Map(ids.map((id, index) => [id, index]))
      const graph = ids.map((id) => ({ id, ...loop.ledger[id]! }))
      const terms = graph.map(({ registrar, settler }) => `Cause(${dense.get(registrar) ?? -1}, ${dense.get(settler) ?? -1})`)
      return {
        proposition: `NoCausalEffects(${dfySeq(terms)}, ${dense.get(root.cause)!}, ${integerSequence(effectsToCheck.map((id) => dense.get(id)!))})`,
        graph,
      }
    }
    const leaks = effects.flatMap((effect) => {
      const path = pathTo(run, root.cause, effect.cause)
      return path === undefined ? [] : [{ effect, path }]
    })
    const property = "This declared read-only event has no causal path to a network request, navigation request, or storage write."
    const violation = "A declared read-only event reaches an external effect through a legal chain of callbacks."
    if (leaks.length === 0) {
      const { proposition, graph } = relation(effects.map(({ cause }) => cause))
      rows.push({ rule: CAUSE, site: root.site, proposition, property, violation, violationExpected: false, witness: { root, graph, effects }, runs: [run] })
    } else
      for (const { effect, path } of leaks) {
        const { proposition, graph } = relation([effect.cause])
        rows.push({
          rule: CAUSE,
          site: effect.site,
          proposition,
          property,
          violation,
          violationExpected: true,
          witness: { root, graph, effect, path: path.map((id) => ({ id, ...loop.ledger[id] })) },
          runs: [run],
        })
      }
  }
}

const considerTiming = (run: BrowserRun, rows: Obligation[]): void => {
  const clock = run.clocks
  if (clock === undefined) return
  for (const comparison of run.host.vm.clockChecks) {
    const { site, timer, check, result, nominal, interval } = comparison
    const elapsedTicks = clock.ticks[check.left]! - clock.ticks[check.right]!
    const elapsed = elapsedTicks / clock.ticksPerMillisecond
    if (elapsed < timer.minimum || checkClock(elapsedTicks, check.op, check.cut) !== result) continue
    const timerTerm = `TimerWindow(${timer.requested}, ${timer.nesting})`
    const parameters = `${clock.ticksPerMillisecond}, ${check.cut.numerator}, ${check.cut.denominator}`
    const proposition =
      result !== nominal
        ? `TimerStableAt(${timerTerm}, ${check.op}, ${elapsedTicks}, ${parameters})`
        : `TimerStableAtAll(${timerTerm}, ${check.op}, ${interval[0]}, ${interval[1]}, ${parameters})`
    rows.push({
      rule: DRIFT,
      site,
      proposition,
      property: "In the explored timer zones, this elapsed-clock condition agrees with the requested timeout delay.",
      violation: "A permitted timer delivery changes the elapsed-clock condition from its outcome at the requested delay.",
      violationExpected: result !== nominal,
      witness: { timer, check, elapsed, elapsedTicks, interval, result, nominal, timings: comparison.choices, throttle: "Unspecified nonnegative browser and task-queue delay" },
      runs: [run],
    })
  }
}

const considerRejections = (run: BrowserRun, rows: Obligation[]): void => {
  for (const promise of run.host.loop.rejections) {
    const { site, rejected, checkpoint, dispatched, handled } = promise
    if (site === undefined) continue
    if (dispatched < 0 && handled < 0) continue
    const unsafe = rejected >= 0 && checkpoint > rejected && dispatched > checkpoint && (handled < 0 || handled > dispatched)
    const safe = handled >= 0 && (dispatched >= 0 ? handled < dispatched : checkpoint < 0 || handled < checkpoint)
    if (!unsafe && !safe) continue
    rows.push({
      rule: REJECT,
      site,
      proposition: `RejectionSafe(${rejected}, ${checkpoint}, ${dispatched}, ${handled})`,
      property: "This rejected promise is handled before its host notification in the explored browser schedules.",
      violation: "The browser can report this rejection before a handler is attached to the same promise.",
      violationExpected: unsafe,
      witness: { promise, tracker: "Rejection snapshot, DOM manipulation task, handled-state recheck" },
      runs: [run],
    })
  }
}

const considerMicrotasks = (run: BrowserRun, rows: Obligation[]): void => {
  for (const checkpoint of run.host.loop.checkpoints) {
    const { cycle, jobs, queued } = checkpoint
    const recurring =
      cycle === undefined
        ? checkpoint.sites
        : run.host.loop.transitions
            .slice(cycle.first, cycle.last)
            .filter((item) => item.detail?.source === "Microtask" && item.operation.startsWith("queue "))
            .flatMap((item) => item.site ?? [])
    if (recurring.length === 0) continue
    for (const site of recurring) {
      rows.push({
        rule: STARVE,
        site,
        proposition: `MicrotasksTerminate(${dfyString(cycle?.before ?? "checkpoint entry")}, ${dfyString(cycle?.after ?? "checkpoint drained")}, ${dfySeq(jobs)}, ${queued})`,
        property: "The reachable microtask checkpoint drains in each explored execution of this callback.",
        violation: "The microtask queue revisits the same projected callback and heap state with pending work, preventing the checkpoint from finishing.",
        violationExpected: cycle !== undefined,
        witness: { checkpoint, recurrence: cycle === undefined ? undefined : [cycle.first, cycle.last], pending: queued, closedNumberSlots: [...run.host.scene.quotient.values()] },
        runs: [run],
      })
    }
  }
  for (const resize of run.host.observers.resizeChecks) {
    const { site, depth, shallowest, before, after, delivered } = resize
    rows.push({
      rule: STARVE,
      site,
      proposition: `ResizeDeliverySafe(${shallowest}, ${depth}, ${dfyString(before)}, ${dfyString(after)})`,
      property: "The modeled rendering step delivers this observed resize without a skipped notification.",
      violation: "Changing an observed box during its callback leaves a resize notification that this rendering pass cannot deliver at that depth.",
      violationExpected: !delivered,
      witness: { resize, phase: "render update" },
      runs: [run],
    })
  }
}

const clickRows = (run: BrowserRun, rows: Obligation[]): void => {
  for (const click of run.host.dom.clickChecks)
    rows.push({
      rule: RACE,
      site: click.site,
      proposition: `ClickDelivered(${click.target}, ${integerSequence(click.deliveries)})`,
      property: "The pressed element receives its click in the projected pointer gesture.",
      violation: "The pressed element is unavailable by click dispatch. This interaction can miss its click handler.",
      violationExpected: !click.deliveries.includes(click.target),
      witness: { click },
      runs: [run],
    })
}

interface Sample {
  readonly access: Access
  readonly run: BrowserRun
  readonly peer: readonly Access[]
}

const distinctQueues = (a: Access, b: Access): boolean => a.task !== b.task && a.arbitration !== b.arbitration

const raceRows = (runs: readonly BrowserRun[], rows: Obligation[]): void => {
  const reads = new Map<string, Sample[]>()
  const finals = new Map<string, Sample[]>()
  for (const run of runs) {
    const writes = new Map<string, Access[]>()
    for (const access of run.host.vm.accesses) {
      if (access.mode !== "write" || access.source === "Script") continue
      const peers = writes.get(access.ref) ?? []
      peers.push(access)
      writes.set(access.ref, peers)
    }
    for (const access of run.host.vm.accesses) {
      if (access.mode !== "read" || access.source === "Script") continue
      const peer = (writes.get(access.ref) ?? []).filter((write) => write.task !== access.task)
      const key = JSON.stringify([run.inputs, access.scope])
      const group = reads.get(key) ?? []
      group.push({ access, run, peer })
      reads.set(key, group)
    }
    for (const [ref, peer] of writes) {
      const access = peer.at(-1)!
      if (!peer.some((write) => write.task !== access.task)) continue
      const key = JSON.stringify([run.inputs, ref])
      const group = finals.get(key) ?? []
      group.push({ access, run, peer })
      finals.set(key, group)
    }
  }
  const analyze = (group: readonly Sample[], read: boolean): void => {
    const baseline = group[0]!
    if (!group.some(({ peer }) => peer.length > 0)) return
    let counterexample: readonly [Sample, Sample, Access, Access] | undefined
    for (const first of group) {
      const alternate = group.find((second) => {
        if (second.access.value === first.access.value) return false
        if (read) {
          const before = first.peer.find(
            (item) =>
              item.order < first.access.order && distinctQueues(item, first.access) && second.peer.some((later) => later.scope === item.scope && later.order > second.access.order)
          )
          const after = before === undefined ? undefined : second.peer.find((item) => item.scope === before.scope)
          if (before === undefined || after === undefined) return false
          counterexample = [first, second, before, after]
          return true
        }
        const before = first.peer.find((item) => item.scope === second.access.scope)
        const after = second.peer.find((item) => item.scope === first.access.scope)
        if (before === undefined || after === undefined || !distinctQueues(first.access, second.access) || before.order >= first.access.order || after.order >= second.access.order)
          return false
        counterexample = [first, second, before, after]
        return true
      })
      if (alternate !== undefined) break
    }
    if (counterexample === undefined && group.some(({ access }) => access.value !== baseline.access.value)) return
    const [first, second, earlier, later] = counterexample ?? [baseline, undefined, undefined, undefined]
    const sites: readonly Site[] = read || second === undefined ? [first.access.site] : [first.access.site, second.access.site]
    const values = [...new Set(group.map(({ access }) => access.value))]
    const property = read ? "This shared read has a stable value in the explored task orders." : "The final shared value is stable in the explored task orders."
    const violation = read
      ? "Two permitted event-loop schedules reorder a shared read and a write, changing the observed value."
      : "Two permitted event-loop schedules reorder writes to the same state, changing its final value."
    const relation =
      second === undefined || earlier === undefined || later === undefined
        ? `ReadStable(${dfySeq(values.map(dfyString))}, ${dfyString(first.access.value)})`
        : `ReadStableAcrossSwap(${earlier.order}, ${first.access.order}, ${read ? second.access.order : later.order}, ${read ? later.order : second.access.order}, ${dfyString(earlier.arbitration)}, ${dfyString(first.access.arbitration)}, ${dfyString(first.access.value)}, ${dfyString(second.access.value)})`
    for (const site of sites)
      rows.push({
        rule: RACE,
        site,
        proposition: relation,
        property,
        violation,
        violationExpected: second !== undefined,
        witness: { first: first.access, second: second?.access, earlier, later, explored: group.length, sourceOrder: read ? "read and write" : "final writes" },
        runs: second === undefined ? [first.run] : [first.run, second.run],
      })
  }
  for (const group of reads.values()) analyze(group, true)
  for (const group of finals.values()) analyze(group, false)
}

export const obligations = (runs: readonly BrowserRun[], active: ReadonlySet<string>): Obligation[] => {
  const rows: Obligation[] = []
  for (const run of runs) {
    if (active.has(DRIFT)) considerTiming(run, rows)
    if (active.has(CAUSE)) considerCausality(run, rows)
    if (active.has(REJECT)) considerRejections(run, rows)
    if (active.has(STARVE)) considerMicrotasks(run, rows)
    if (active.has(RACE)) clickRows(run, rows)
  }
  if (active.has(RACE)) raceRows(runs, rows)
  return rows
}
