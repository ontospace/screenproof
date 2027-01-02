// Compose exact client-operation paths and return projections with Prisma's
// kernel. Preserve a path's conditions as solver inputs and replay feasible
// errors before reporting them.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import { runZ3Smt2 } from "../../verify/smt"
import { optZ3Fields, type FrameworkComposeOptions } from "../compose-helpers"
import type { PrismaObligation } from "./extract-helpers"
import type { ClientOperation, ProjectionPath } from "./projection-flow"
import { bgroup, type RaceBool } from "./race-terms"
import { buildTenantMethod, confirmTenant } from "./tenant-proof"

const collect = (expr: RaceBool, vars: Map<string, string>): void => {
  if (expr.kind === "atom" && !vars.has(expr.key)) vars.set(expr.key, `branch${vars.size}`)
  else if (expr.kind === "not") collect(expr.inner, vars)
  else if (expr.kind === "and" || expr.kind === "or") expr.args.forEach((part) => collect(part, vars))
}
const emit = (expr: RaceBool, vars: ReadonlyMap<string, string>, smt: boolean): string => {
  if (expr.kind === "constant") return String(expr.value)
  if (expr.kind === "atom") {
    const varName = vars.get(expr.key)!
    return smt ? `(= ${varName} 1)` : varName
  }
  if (expr.kind === "not") return smt ? `(not ${emit(expr.inner, vars, smt)})` : `!(${emit(expr.inner, vars, smt)})`
  if (expr.kind === "key-eq") throw new Error("unexpected source key predicate")
  const args = expr.args.map((x) => emit(x, vars, smt))
  return smt ? `(${expr.kind} ${args.join(" ")})` : `(${args.join(expr.kind === "and" ? " && " : " || ")})`
}

const renderOp = (op: ClientOperation, id: number, tx: string): string => {
  const client = op.client === tx ? "TxScoped" : "OuterClient"
  return op.operation === "read"
    ? `ReadThrough(${client})`
    : op.operation === "delete"
      ? `WriteThrough(TxDelete(${client}, ${id}))`
      : `WriteThrough(TxWrite(${client}, Row(${id}, 0, true)))`
}

const complete = (ob: PrismaObligation): readonly ProjectionPath[] => (ob.paths ?? []).filter((p) => p.reason === undefined)
const applicable = (ob: PrismaObligation, p: ProjectionPath): boolean =>
  ob.ruleId === "prisma/tx-client-escape"
    ? p.operations.some((op) => ob.txTarget === undefined || op.site === ob.txTarget)
    : ob.projectionSite !== undefined && p.sources.includes(ob.projectionSite)

export const buildPrismaSourceMethod = (name: string, ob: PrismaObligation): string | undefined => {
  if (ob.ruleId === "prisma/tenant-scope-missing") return ob.tenantModel !== undefined ? buildTenantMethod(name, ob.tenantModel) : undefined
  if (ob.ruleId !== "prisma/tx-client-escape" && ob.ruleId !== "prisma/sensitive-field-leak") return undefined
  const paths = complete(ob).filter((p) => applicable(ob, p))
  if (paths.length === 0) return undefined
  const labels = new Map<string, string>()
  for (const path of paths) {
    collect(path.test, labels)
    path.fields.forEach((o) => collect(o.present, labels))
  }
  const fields = ob.projectedFields ?? []
  const fieldSet = (set: readonly string[]): string =>
    `{${set
      .map((f) => fields.indexOf(f))
      .filter((i) => i >= 0)
      .join(", ")}}`
  const lines = [`  method ${name}(${[...labels.values()].map((v) => `${v}: bool`).join(", ")}) returns (safe: bool)`, "    ensures safe", "  {", "    safe := true;"]
  for (const path of paths) {
    lines.push(`    if ${emit(path.test, labels, false)} {`)
    if (ob.ruleId === "prisma/tx-client-escape" && ob.txClient !== undefined) {
      const operations = path.operations.filter((op) => ob.txTarget === undefined || op.site === ob.txTarget)
      const seq = operations.map((op, i) => renderOp(op, i, ob.txClient!)).join(", ")
      lines.push(`      var operations: seq<TxSourceOp> := [${seq}];`, "      safe := safe && AllSourceOpsScoped(operations);")
    }
    if (ob.ruleId === "prisma/sensitive-field-leak") {
      const alwaysExposed: number[] = []
      const conditionalByGuard = new Map<string, { readonly test: RaceBool; readonly cols: number[] }>()
      for (const origin of path.fields) {
        const column = fields.indexOf(origin.column)
        if (origin.site !== ob.projectionSite || column === -1) continue
        if (origin.present.kind === "constant") {
          if (origin.present.value && !alwaysExposed.includes(column)) alwaysExposed.push(column)
          continue
        }
        const cond = emit(origin.present, labels, false)
        const group = conditionalByGuard.get(cond)
        if (group === undefined) conditionalByGuard.set(cond, { test: origin.present, cols: [column] })
        else if (!group.cols.includes(column)) group.cols.push(column)
      }
      const initSet = `{${alwaysExposed.join(", ")}}`
      const condTerms = [...conditionalByGuard.entries()].map(([cond, { cols }]) => `(if ${cond} then {${cols.join(", ")}} else {})`)
      const exposedExpr = condTerms.length === 0 ? initSet : alwaysExposed.length === 0 ? condTerms.join(" + ") : `${initSet} + ${condTerms.join(" + ")}`
      lines.push(`      var exposed: set<nat> := ${exposedExpr};`)
      lines.push(`      safe := safe && ExcludesSensitive(${fieldSet(fields)}, ${fieldSet(ob.sensitiveFields ?? [])}, Select(exposed));`)
    }
    lines.push("    }")
  }
  return [...lines, "  }"].join("\n")
}

const findPath = async (guards: readonly RaceBool[], ob: PrismaObligation, opts: FrameworkComposeOptions): Promise<{ status: string; index?: number }> => {
  if (guards.length === 0) return { status: "unsat" }
  const vars = new Map<string, string>()
  guards.forEach((g) => collect(g, vars))
  const parts = guards.map((g, index) => `(and (= path ${index}) ${emit(g, vars, true)})`)
  const src = [
    "(set-logic QF_LIA)",
    "(declare-const path Int)",
    ...[...vars.values()].flatMap((v) => [`(declare-const ${v} Int)`, `(assert (or (= ${v} 0) (= ${v} 1)))`]),
    `(assert ${parts.length === 1 ? parts[0]! : `(or ${parts.join(" ")})`})`,
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  const result = await runZ3Smt2(src, { logic: "QF_LIA", ruleId: ob.ruleId, ...optZ3Fields(opts) })
  const index = parseSmtIntModel(result.model).get("path")
  return { status: result.status, ...(index !== undefined ? { index } : {}) }
}

export const recordPrismaSource = async (
  ob: PrismaObligation,
  member: BayleafMemberOutcome | undefined,
  opts: FrameworkComposeOptions,
  proved: ReceiptClaim[],
  findings: ReceiptFinding[]
): Promise<void> => {
  const location = `${ob.file}:${ob.line}`
  const inconclusive = (reason: string): void => {
    findings.push({
      severity: "inconclusive",
      code: ob.ruleId,
      location,
      level: "unverified",
      message: `Prisma check on "${ob.subject}" is inconclusive: ${reason}.`,
    })
  }
  const claim = (property: string, detail: string): void => {
    proved.push({
      ruleId: ob.ruleId,
      file: ob.file,
      line: ob.line,
      subject: ob.subject,
      level: "smt-proved",
      property,
      detail,
    })
  }
  const refute = (message: string, witness: string): void => {
    findings.push({
      severity: ob.ruleId === "prisma/sensitive-field-leak" ? "warning" : "error",
      code: ob.ruleId,
      location,
      level: "smt-proved",
      message,
      counterexample: witness,
    })
  }

  if (ob.ruleId === "prisma/tenant-scope-missing") {
    if (ob.tenantModel === undefined) return inconclusive(ob.incomplete ?? "missing source WHERE model")
    if (member?.outcome === "Errors") {
      const actual = await confirmTenant(ob.tenantModel, ob.ruleId, opts, true)
      return actual.trace !== undefined
        ? refute(`The WHERE on "${ob.subject}" can affect a row outside its tenant scope.`, actual.trace)
        : inconclusive(`foreign-row witness did not replay (${actual.status})`)
    }
    if (member?.outcome !== "Correct") return inconclusive(`Bayleaf returned ${member?.outcome ?? "unavailable"}`)
    const reachable = await confirmTenant(ob.tenantModel, ob.ruleId, opts, false)
    return reachable.status === "sat"
      ? claim(
          "A row selected by the WHERE belongs to the supplied tenant scope.",
          "Bayleaf evaluated the actual filter against the Prisma kernel with predicate omission and Boolean groups. The caller supplies the authorized tenant value."
        )
      : inconclusive(`the WHERE matches no modeled row (${reachable.status})`)
  }

  const paths = complete(ob).filter((p) => applicable(ob, p))
  if (member?.outcome === "Errors") {
    const violations = paths.flatMap((p) =>
      ob.ruleId === "prisma/tx-client-escape"
        ? p.operations.flatMap((op) =>
            op.client !== ob.txClient && (ob.txTarget === undefined || op.site === ob.txTarget)
              ? [{ g: p.test, trace: `The feasible callback path executes ${op.label} at line ${op.line} on the outer client.` }]
              : []
          )
        : p.fields.flatMap((o) =>
            o.site === ob.projectionSite && ob.sensitiveFields?.includes(o.column) === true
              ? [{ g: bgroup("and", [p.test, o.present]), trace: `The feasible return path carries the source field "${o.column}" from "${ob.subject}".` }]
              : []
          )
    )
    const checked = await findPath(
      violations.map((v) => v.g),
      ob,
      opts
    )
    const witness = checked.index !== undefined ? violations[checked.index]?.trace : undefined
    return witness !== undefined ? refute(ob.message, witness) : inconclusive(`Bayleaf finding did not replay (${checked.status})`)
  }
  const incomplete = (ob.paths ?? []).filter((p) => p.reason !== undefined)
  if (incomplete.length > 0) {
    const check = await findPath(
      incomplete.map((p) => p.test),
      ob,
      opts
    )
    if (check.status !== "unsat") return inconclusive([...new Set(incomplete.map((p) => p.reason))].join(", "))
  }
  if (member?.outcome !== "Correct") return inconclusive(`Bayleaf returned ${member?.outcome ?? "unavailable"}`)
  const reach = await findPath(
    paths.map((p) => p.test),
    ob,
    opts
  )
  if (reach.status !== "sat") return inconclusive(`no relevant source path was reachable (${reach.status})`)
  if (ob.ruleId === "prisma/tx-client-escape")
    claim("Modeled Prisma operations route through the callback client.", "Bayleaf evaluated client routing over the extracted operation sequences.")
  else
    claim(
      "The return value excludes sensitive fields from the modeled Prisma record.",
      "Bayleaf checked source field origins after Prisma projection and JavaScript destructuring, assignment, and object spread."
    )
}
