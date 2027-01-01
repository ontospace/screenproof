import { always, both, guardTestId, negate, searchCondition } from "../../check/routing/condition"
import { safeDafnyIdent, type FrameworkComposeOptions } from "../compose-helpers"
import { routeGuardDafny } from "./guard-dafny"
import type { ExpoOfflineSyncInput, OfflineJournal, OfflineKey, OfflineObligation, OfflineRetry, OfflineRollback } from "./offline-model"
import { composeProof, dafnyString, missingProof, offlineRule, type ExpoKernelComposeResult, type FrameworkObligation } from "./proof"

interface OfflineParts {
  readonly source: string
  readonly obligation: FrameworkObligation
}

const bracket = (params: string, more: readonly string[]): string => [...more, ...(params === "" ? [] : [params])].join(", ")
const emitGuard = (guard: ReturnType<typeof routeGuardDafny>): string => (guard.consistency === "true" ? guard.expression : `(${guard.consistency}) && (${guard.expression})`)

const rollbackParts = (plan: OfflineRollback, name: string): OfflineParts => {
  const { operation } = plan
  const givenFilter = operation.kind === "filter" ? operation : undefined
  const sourceFormula = givenFilter === undefined ? plan.guard : both(plan.guard, givenFilter.keep)
  const matchKey = givenFilter === undefined ? undefined : guardTestId(givenFilter.matchesFailed)
  const guard = routeGuardDafny(plan.guard)
  const keep = routeGuardDafny(sourceFormula, (test) => (guardTestId(test) === matchKey ? "item == failed" : undefined))
  // One shared argument list for all guard inputs; the equality test is emitted as a
  // relation between the actual row token and failed mutation token.
  const path = routeGuardDafny(plan.guard, () => undefined)
  const keepNames = new Map([...keep.tests].map(([id, test]) => [guardTestId(test), id]))
  const pathExpr = givenFilter === undefined ? emitGuard(guard) : routeGuardDafny(plan.guard, (test) => keepNames.get(guardTestId(test))).expression
  const args = bracket(givenFilter === undefined ? path.parameters : keep.parameters, ["current: seq<int>", "snapshot: seq<int>", "failed: int", "committed: int"])
  const extra = givenFilter === undefined ? [...path.tests.keys()] : [...keep.tests.keys()]
  const call = `UserRollback_${name}(current, snapshot, failed${extra.length > 0 ? `, ${extra.join(", ")}` : ""})`
  const operationExpr = operation.kind === "restore" ? "snapshot" : operation.kind === "identity" ? "current" : `RetainCacheRows(current, item => ${keep.expression})`
  const requirements = [
    "    requires failed in current && committed in current && failed != committed",
    ...(operation.kind === "restore" ? ["    requires current == snapshot + [failed, committed] && failed !in snapshot && committed !in snapshot"] : []),
  ].join("\n")
  const source = `  function UserRollback_${name}(${bracket(givenFilter === undefined ? path.parameters : keep.parameters, ["current: seq<int>", "snapshot: seq<int>", "failed: int"])}): seq<int>
  { ${operationExpr} }
  lemma ${name}(${args})
${requirements}
    ensures (${pathExpr}) ==> (committed in ${call} && failed !in ${call})
  {
    ${operation.kind === "filter" ? `RetainCacheMembership(current, item => ${keep.expression}, committed);\n    RetainCacheMembership(current, item => ${keep.expression}, failed);` : ""}
  }`
  const witness = (): string | undefined => {
    if (operation.kind === "restore")
      return JSON.stringify({ queryKey: plan.queryKey, snapshot: [3], beforeRollback: [3, 1, 2], afterRollback: [3], failed: 1, concurrentCommit: 2 })
    if (operation.kind === "identity")
      return JSON.stringify({
        queryKey: plan.queryKey,
        beforeRollback: plan.cacheInitiallyAbsent ? [1, 2] : [3, 1, 2],
        afterRollback: plan.cacheInitiallyAbsent ? [1, 2] : [3, 1, 2],
        failed: 1,
        concurrentCommit: 2,
      })
    const dropsOther = searchCondition(both(plan.guard, negate(operation.matchesFailed), negate(operation.keep)))
    const keepsFailed = searchCondition(both(plan.guard, operation.matchesFailed, operation.keep))
    if (dropsOther.status !== "sat" && keepsFailed.status !== "sat") return undefined
    return JSON.stringify({
      queryKey: plan.queryKey,
      beforeRollback: [1, 2],
      failed: 1,
      concurrentCommit: 2,
      ...(dropsOther.status === "sat"
        ? { droppedConcurrentCommit: 2, path: [...dropsOther.assignment] }
        : keepsFailed.status === "sat"
          ? { retainedFailed: 1, path: [...keepsFailed.assignment] }
          : {}),
    })
  }
  return {
    source,
    obligation: {
      member: name,
      location: plan.location,
      witness,
      message:
        operation.kind === "restore"
          ? "Restoring the wholesale TanStack snapshot can erase a concurrent committed cache entry."
          : "The rollback can drop a concurrent committed cache entry or retain the failed optimistic entry.",
    },
  }
}

const retryParts = (item: OfflineRetry, name: string): OfflineParts => {
  const guard = routeGuardDafny(item.guard)
  const variables = new Map<string, string>()
  const key = (v: OfflineKey): string => {
    if (v.kind === "missing") return "NoWireKey"
    if (v.kind === "string") return `WireKey(${dafnyString(v.value)})`
    if (!variables.has(v.id)) variables.set(v.id, `mutationKey${variables.size}`)
    return `WireKey(${variables.get(v.id)})`
  }
  const first = key(item.first),
    next = key(item.retry)
  const params = bracket(
    guard.parameters,
    [...variables.values()].map((id) => `${id}: string`)
  )
  const source = `  lemma ${name}(${params})
    ensures (${emitGuard(guard)}) ==> StableReplayKey(${first}, ${next})
  {}`
  return {
    source,
    obligation: {
      member: name,
      location: item.location,
      message: "The retried TanStack mutation sends a missing or different idempotency key.",
      witness: () => {
        const firstSample = item.first.kind === "string" ? item.first.value : item.first.kind === "missing" ? undefined : (item.first.sample ?? "request-1")
        const nextSample = item.retry.kind === "string" ? item.retry.value : item.retry.kind === "missing" ? undefined : (item.retry.sample ?? "request-2")
        if (first === next && firstSample !== undefined) return undefined
        return JSON.stringify({ endpoint: item.endpoint, first: firstSample ?? null, retry: nextSample ?? null })
      },
    },
  }
}

const journalParts = (item: OfflineJournal, name: string): OfflineParts[] => {
  const guard = routeGuardDafny(item.guard)
  return item.reads.map((read, index) => {
    const member = `${name}_${index}`
    let pending = 0
    const layout = item.queueLayout.map((part) => (part === "prior" ? "prior" : `[queued[${pending++}]]`)).join(" + ") || "[]"
    const extra = item.writes.flatMap((write, i) => (write.awaited ? [] : [`finished${i}: bool`]))
    const schedule = [`      var log0 := map[${dafnyString(item.queueKey)} := prior];`]
    for (const [i, write] of item.writes.entries()) {
      const version = write.data === "queue" ? "next" : write.data === "old-queue" ? "prior" : "[]"
      schedule.push(
        `      var log${i + 1} := AtQueueAcknowledgment(log${i}, JournalWrite(${dafnyString(write.key)}, ${version}, ${write.awaited}), ${write.awaited ? "true" : `finished${i}`});`
      )
    }
    const source = `  lemma ${member}(${bracket(guard.parameters, ["prior: seq<int>", "queued: seq<int>", ...extra])})
    requires |queued| == ${pending}
    ensures (${emitGuard(guard)}) ==>
      var next := ${layout};
${schedule.join("\n")}
      next == prior + queued && RestoreAcknowledgedQueue(log${item.writes.length}, JournalRead(${dafnyString(read.key)}, ${read.decoded}, ${read.awaited})) == next
  {}`
    const witness = (): string | undefined => {
      const prior = [1]
      const queued = Array.from({ length: pending }, (_, i) => i + 2)
      let use = 0
      const next = item.queueLayout.flatMap((part) => (part === "prior" ? prior : [queued[use++]!]))
      const writes = item.writes.filter((write) => write.awaited)
      const stored = writes.at(-1)
      const restored =
        !read.decoded || !read.awaited || read.key !== item.queueKey ? [] : stored === undefined || stored.data === "old-queue" ? prior : stored.data === "empty" ? [] : next
      if (JSON.stringify(next) === JSON.stringify([...prior, ...queued]) && JSON.stringify(restored) === JSON.stringify(next)) return undefined
      return JSON.stringify({ expected: [...prior, ...queued], returned: next, restored, queueKey: item.queueKey, readKey: read.key, writes })
    }
    return {
      source,
      obligation: {
        member,
        location: item.location,
        message: "The acknowledged AsyncStorage queue can reorder writes or lose pending mutations after restart.",
        witness,
      },
    }
  })
}

const legacyObligations = (input: ExpoOfflineSyncInput): OfflineObligation[] => {
  const location = input.file ?? input.name
  const obligations: OfflineObligation[] = []
  const matchesFailed = { kind: "input", key: "rowHasFailedMutationId", label: "row mutation id equals failed mutation id" } as const
  if (input.rollbackMode !== undefined)
    obligations.push({
      kind: "rollback",
      queryKey: input.name,
      location,
      guard: always,
      operation: input.rollbackMode === "wholesale" ? { kind: "restore", snapshotKey: input.name } : { kind: "filter", matchesFailed, keep: negate(matchesFailed) },
    })
  if (input.idempotencyKeyStable !== undefined) {
    obligations.push({
      kind: "retry",
      endpoint: input.name,
      guard: always,
      location,
      first: { kind: "input", id: "original", label: "original mutation key" },
      retry: { kind: "input", id: input.idempotencyKeyStable ? "original" : "replacement", label: "retry mutation key" },
    })
  }
  if (input.persistsLog !== undefined)
    obligations.push({
      kind: "journal",
      queueKey: input.name,
      queueLayout: ["prior", "queued"],
      location,
      guard: always,
      writes: [{ key: input.name, data: input.persistsLog ? "queue" : "old-queue", awaited: true }],
      reads: [{ key: input.name, decoded: true, awaited: true }],
    })
  return obligations
}

export const verifyExpoOfflineSyncWithBayleaf = async (input: ExpoOfflineSyncInput, opts: FrameworkComposeOptions = {}): Promise<ExpoKernelComposeResult> => {
  const module = `ExpoSync_${safeDafnyIdent(input.name, "sync")}`
  const subject = input.file ?? input.name
  const plans = input.obligations ?? legacyObligations(input)
  const aspects = [...new Set(plans.map((plan) => plan.kind))].map((kind) =>
    kind === "rollback"
      ? "optimistic rollback preserves unrelated committed keys"
      : kind === "retry"
        ? "retries reuse their idempotency keys"
        : "the acknowledged journal survives restart"
  )
  const property = aspects.length > 0 ? `Expo offline sync: ${aspects.join(", ")}` : "Expo offline sync replay and conflict behavior"
  const id = { kernelId: "expo/OfflineSync", subject, property, ruleId: offlineRule }
  const absent = (reason: string) => missingProof(id, "ExpoOfflineSync", reason)
  if (input.extractionIssues?.[0] !== undefined) return absent(input.extractionIssues[0])
  if (plans.length > 200) return absent("The Expo queue extraction exceeded the state and replay path budget.")
  const members: OfflineParts[] = []
  for (const [index, plan] of plans.entries()) {
    const reach = searchCondition(plan.guard)
    if (reach.status === "unsat") continue
    if (reach.status === "budget") return absent(`Could not establish offline operation feasibility at ${plan.location}.`)
    const name = `OfflineStep_${index}`
    if (plan.kind === "rollback") members.push(rollbackParts(plan, name))
    else if (plan.kind === "retry") members.push(retryParts(plan, name))
    else members.push(...journalParts(plan, name))
  }
  if (members.length === 0) return absent("No reachable Expo offline operation supplied a proof obligation.")
  const result = await composeProof(
    id,
    module,
    `module ${module} {
  import opened ExpoOfflineSync
${members.map((piece) => piece.source).join("\n")}
}`,
    members.map((piece) => piece.obligation),
    opts
  )
  if (result.result.status === "refuted" && result.witness === undefined) {
    return absent("Bayleaf reported a failure without a replayable offline trace.")
  }
  return result
}
