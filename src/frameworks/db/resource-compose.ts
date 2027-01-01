// Compose source resource paths with the DB kernel typestate transitions.
// Branch guards and receiver identities remain explicit in every obligation.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { runZ3Smt2 } from "../../verify/smt"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import { optZ3Fields, type FrameworkComposeOptions } from "../compose-helpers"
import type { RaceBool } from "../prisma/race-terms"
import type { DbObligation } from "./extract"
import type { ResourceOp, ResourcePath } from "./resource-flow"

const gatherAtoms = (b: RaceBool, labels: Map<string, string>): void => {
  if (b.kind === "atom" && !labels.has(b.key)) labels.set(b.key, `branch${labels.size}`)
  else if (b.kind === "not") gatherAtoms(b.inner, labels)
  else if (b.kind === "or" || b.kind === "and") b.args.forEach((x) => gatherAtoms(x, labels))
}

const dafnyGuard = (p: RaceBool, labels: ReadonlyMap<string, string>): string => {
  if (p.kind === "constant") return String(p.value)
  if (p.kind === "atom") return labels.get(p.key)!
  if (p.kind === "not") return `!(${dafnyGuard(p.inner, labels)})`
  if (p.kind === "key-eq") throw new Error("unexpected scalar guard in resource workflow")
  return `(${p.args.map((x) => dafnyGuard(x, labels)).join(p.kind === "and" ? " && " : " || ")})`
}

const smtGuard = (p: RaceBool, labels: ReadonlyMap<string, string>): string => {
  if (p.kind === "constant") return String(p.value)
  if (p.kind === "atom") return `(= ${labels.get(p.key)!} 1)`
  if (p.kind === "not") return `(not ${smtGuard(p.inner, labels)})`
  if (p.kind === "key-eq") throw new Error("unexpected scalar guard in resource workflow")
  return `(${p.kind} ${p.args.map((x) => smtGuard(x, labels)).join(" ")})`
}

const targetIn = (ob: DbObligation, path: ResourcePath): ResourceOp | undefined =>
  path.ops.find((op) => op.site === ob.resourceSite && op.kind === (ob.ruleId === "db/lock-unreleased" ? "lock" : ob.queryAfterEnd ? "query" : "begin"))

const txPath = (ob: DbObligation, path: ResourcePath, target: ResourceOp): string[] => {
  const lines = ["var pool := InitPool();", "var watch := false;"]
  const operations: Partial<Record<ResourceOp["kind"], string>> = {
    checkout: "Checkout(0)",
    begin: "BeginTx(0)",
    commit: "CommitTx(0)",
    rollback: "RollbackTx(0)",
    drop: "ReleaseConn(0, true)",
    query: "QueryClient(0)",
  }
  // A source function can receive an already checked-out client. The
  // transaction obligation starts with that client idle in this unit of work.
  if (!path.ops.some((op) => op.key === target.key && op.kind === "checkout")) lines.push("pool := StepPool(pool, Checkout(0));")
  for (const op of path.ops) {
    if (op.key !== target.key) continue
    const lowered = operations[op.kind]
    if (lowered === undefined) continue
    if (op === target && ob.queryAfterEnd) lines.push("var observedTerminal := pool.terminalQueries;")
    lines.push(`pool := StepPool(pool, ${lowered});`)
    if (op === target) {
      if (ob.queryAfterEnd) lines.push("bad := bad || pool.terminalQueries > observedTerminal;")
      else lines.push("watch := true;")
    }
  }
  if (!ob.queryAfterEnd) lines.push("bad := bad || (watch && (0 in pool.leaked || (0 in pool.checkedOut && pool.checkedOut[0].InTx?)));")
  return lines
}

const lockPath = (path: ResourcePath, target: ResourceOp): string[] => {
  const locks = path.ops.filter((o) => o.kind === "lock" && o.key === target.key)
  const owner = (token: string | undefined): number => locks.findIndex((o) => o.token === token)
  const lines = ["var service := InitLockService();", "var legal := true;", "var transferred := false;"]
  for (const op of path.ops) {
    if (op.key !== target.key) continue
    if (op.kind === "lock") {
      const client = owner(op.token)
      lines.push("legal := legal && service.holder.None?;", `service := StepLock(service, Acquire(${client}));`, `var token${client} := service.currentToken;`)
    } else if (op.kind === "unlock") {
      const client = owner(op.token)
      if (client < 0 && op.token === undefined) lines.push("if service.holder.Some? { service := StepLock(service, ReleaseFinally(service.holder.value, service.currentToken)); }")
      if (client >= 0) lines.push(`service := StepLock(service, ReleaseFinally(${client}, token${client}));`)
    } else if (op.kind === "hand-off" && op.token === target.token) lines.push("transferred := true;")
  }
  lines.push(`bad := bad || (legal && !transferred && service.holder == Some(${owner(target.token)}));`)
  return lines
}

export const buildResourceMethod = (name: string, ob: DbObligation): string | undefined => {
  if (ob.resource === undefined || ob.resourceSite === undefined) return undefined
  const cases = ob.resource.paths.flatMap((path) => {
    const target = targetIn(ob, path)
    if (target === undefined || path.reason !== undefined) return []
    return [{ path, target }]
  })
  if (cases.length === 0) return undefined
  const labels = new Map<string, string>()
  cases.forEach(({ path }) => gatherAtoms(path.guard, labels))
  const out = [`  method ${name}(${[...labels.values()].map((v) => `${v}: bool`).join(", ")}) returns (bad: bool)`, "    ensures !bad", "  {", "    bad := false;"]
  for (const { path, target } of cases) {
    const transitions = ob.ruleId === "db/lock-unreleased" ? lockPath(path, target) : txPath(ob, path, target)
    out.push(`    if ${dafnyGuard(path.guard, labels)} {`, ...transitions.map((line) => `      ${line}`), "    }")
  }
  return [...out, "  }"].join("\n")
}

const replay = (ob: DbObligation, path: ResourcePath, target: ResourceOp): boolean => {
  let phase = "idle"
  let leak = false
  let holder: string | undefined
  let watch = false
  for (const op of path.ops) {
    if (op.key !== target.key) continue
    if (op.kind === "checkout") {
      if (phase === "released") phase = "idle"
    } else if (op.kind === "begin") {
      if (phase !== "released") phase = "open"
      if (op === target) watch = true
    } else if (op.kind === "commit" || op.kind === "rollback") {
      if (phase === "open") phase = "ended"
    } else if (op.kind === "drop") {
      leak ||= phase === "open"
      phase = "released"
    } else if (op.kind === "query" && op === target && ob.queryAfterEnd && phase === "released") return true
    else if (op.kind === "lock") {
      if (holder !== undefined) return false
      holder = op.token
    } else if (op.kind === "unlock" && (op.token === undefined || op.token === holder)) holder = undefined
    else if (op.kind === "hand-off" && op.token === holder) holder = undefined
  }
  return ob.ruleId === "db/lock-unreleased" ? holder === target.token : !ob.queryAfterEnd && watch && (leak || phase === "open")
}

const guardQuery = (guards: readonly RaceBool[], withModel = false): string => {
  const labels = new Map<string, string>()
  guards.forEach((g) => gatherAtoms(g, labels))
  const x = guards.map((g, index) => `(and (= path ${index}) ${smtGuard(g, labels)})`)
  return [
    "(set-logic QF_LIA)",
    "(declare-const path Int)",
    ...[...labels.values()].flatMap((v) => [`(declare-const ${v} Int)`, `(assert (or (= ${v} 0) (= ${v} 1)))`]),
    `(assert ${x.length === 0 ? "false" : x.length === 1 ? x[0]! : `(or ${x.join(" ")})`})`,
    "(check-sat)",
    ...(withModel ? ["(get-model)"] : []),
  ].join("\n")
}

export const recordResourceResult = async (
  ob: DbObligation,
  member: BayleafMemberOutcome | undefined,
  opts: FrameworkComposeOptions,
  proved: ReceiptClaim[],
  findings: ReceiptFinding[]
): Promise<void> => {
  const location = `${ob.file}:${ob.line}`
  const inconclusive = (why: string): void => {
    findings.push({ severity: "inconclusive", code: ob.ruleId, location, message: `Resource workflow "${ob.subject}" could not be verified: ${why}.`, level: "unverified" })
  }
  if (ob.resource === undefined || ob.resourceSite === undefined) return inconclusive("missing source resource model")
  const all = ob.resource.paths
  const opaque = all.filter((path) => path.reason !== undefined)
  const paths = all.flatMap((path) => {
    const target = targetIn(ob, path)
    return target !== undefined && path.reason === undefined ? [{ path, target }] : []
  })
  const z3 = { logic: "QF_LIA" as const, ruleId: ob.ruleId, ...optZ3Fields(opts) }
  if (member?.outcome === "Errors") {
    for (const { path, target } of paths) {
      if (!replay(ob, path, target)) continue
      const checked = await runZ3Smt2(guardQuery([path.guard], true), z3)
      if (checked.status !== "sat") continue
      const branches = [...parseSmtIntModel(checked.model)].filter(([name]) => name.startsWith("branch")).map(([name, value]) => `${name}=${value ? "true" : "false"}`)
      const steps = path.ops.map((o) => `${o.kind} at line ${o.line}`).join(" -> ")
      findings.push({
        severity: "error",
        code: ob.ruleId,
        location,
        message:
          ob.ruleId === "db/lock-unreleased"
            ? `Lock "${ob.subject}" can remain held when execution leaves the function.`
            : ob.queryAfterEnd
              ? `"${ob.subject}" can use a connection after release.`
              : `Manual transaction "${ob.subject}" can remain open or be returned to the pool before rollback.`,
        level: "smt-proved",
        counterexample: `Replayed ${steps}${branches.length > 0 ? ` (${branches.join(", ")})` : ""}.`,
      })
      return
    }
    return inconclusive("the Bayleaf result did not replay on a feasible path")
  }
  if (opaque.length > 0) {
    const incomplete = await runZ3Smt2(guardQuery(opaque.map((p) => p.guard)), z3)
    if (incomplete.status !== "unsat") return inconclusive([...new Set(opaque.map((p) => p.reason))].join(", "))
  }
  if (member?.outcome !== "Correct") return inconclusive(`Bayleaf member status ${member?.outcome ?? "unavailable"}`)
  const reachable = await runZ3Smt2(guardQuery(paths.map((p) => p.path.guard)), z3)
  if (reachable.status !== "sat") return inconclusive(`resource operation reachability returned ${reachable.status}`)
  const detail =
    ob.ruleId === "db/lock-unreleased"
      ? "Bayleaf verified feasible source paths composed with the lock kernel. Release calls succeed and the lease does not expire during the modeled path."
      : "Bayleaf verified feasible source paths composed with the pool kernel. Required rollback and release calls succeed."
  proved.push({
    ruleId: ob.ruleId,
    file: ob.file,
    line: ob.line,
    subject: ob.subject,
    property:
      ob.ruleId === "db/lock-unreleased"
        ? "Acquired lock ownership is released or transferred on function exit."
        : ob.queryAfterEnd
          ? "The client remains checked out at the query."
          : "No exit leaves the manual transaction open.",
    level: "smt-proved",
    detail,
  })
}
