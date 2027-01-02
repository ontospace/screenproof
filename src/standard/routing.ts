import { mapAsync } from "../lang/ts/async"
import { verifyRouteTable } from "../check/routing"
import { byOwner, ownerKey } from "../check/routing/machine"
import { extractRoutes } from "../extract/routes"
import { computeDigest, mintEngineReceipt } from "../receipt"
import type { SourceBatch } from "./define"

// sourceIndex shares an immutable codeFiles array only within one snapshot.
// The catalogue includes path-only inputs as well as parsed source bodies.
const catalogues = new WeakMap<
  SourceBatch["codeFiles"],
  {
    readonly paths: readonly string[]
    readonly ts: SourceBatch["ts"]
    readonly result: Awaited<ReturnType<typeof extractRoutes>>
  }
>()

/** Share one route extraction between the framework and routing passes. */
export const routesOf = async (ctx: Pick<SourceBatch, "ts" | "opts" | "codeFiles" | "getAst">) => {
  const paths = ctx.opts.project.files
  const prior = catalogues.get(ctx.codeFiles)
  if (prior?.paths === paths && prior.ts === ctx.ts) return prior.result
  const files = await mapAsync(ctx.codeFiles, async (f) => ({ source: f.code, filePath: f.path, sourceFile: await ctx.getAst(f.path, f.code) }))
  const result = await extractRoutes({ filePaths: paths, ts: ctx.ts, files })
  catalogues.set(ctx.codeFiles, { paths, ts: ctx.ts, result })
  return result
}

const at = (source: { readonly file: string; readonly line?: number }): string => (source.line === undefined ? source.file : `${source.file}:${source.line}`)

/** A failed or partial router must not acquire a successful sibling's proof. */
export const analyzeRoutes = async (ctx: SourceBatch): Promise<void> => {
  const code = "core/routing"
  if (!ctx.opts.enabledRuleIds.has(code) || ctx.codeFiles.length === 0) return
  const { routeTable, entries, issues } = await routesOf(ctx)
  if (entries.length === 0 && issues.length === 0) return
  ctx.coveredRuleIds.add(code)
  const origins = new Map(entries.map((route) => [route.id, route]))
  const incomplete = Map.groupBy(issues, (issue) => ownerKey(issue.owner))
  for (const issue of issues) {
    ctx.findings.push({ code, severity: "inconclusive", level: "unverified", location: at(issue), message: issue.reason })
  }

  for (const routes of byOwner(routeTable.routes)) {
    const first = routes[0]!
    const origin = origins.get(first.id)!
    const unresolved = [...(incomplete.get(ownerKey()) ?? []), ...(incomplete.get(ownerKey(first.owner)) ?? [])]
    const report = verifyRouteTable({ routes, issues: unresolved })
    const complete = !report.inconclusive
    const queryDigest = computeDigest(JSON.stringify([routes, routes.map((r) => at(origins.get(r.id)!))]))
    const receipt = complete
      ? mintEngineReceipt({
          ruleId: code,
          engine: "dfa",
          status: "checked",
          projection: report.findings.length === 0 ? "holds" : "violated",
          queryDigest,
          assertionCount: report.stateCount,
        })
      : undefined
    for (const finding of report.findings) {
      // Reported at its physical origin above, even when the owner has no
      // statically known branches.
      if (finding.code === "incomplete-router") continue
      const other = finding.relatedRouteId && origins.get(finding.relatedRouteId)
      ctx.findings.push({
        code,
        severity: complete ? finding.severity : "inconclusive",
        location: at(origins.get(finding.routeId)!),
        message: finding.message + (other ? ` Related route at ${at(other)}.` : ""),
        level: complete ? "static-ir-proved" : "unverified",
        ...(receipt ? { receipt } : {}),
        ...(complete && finding.witness !== undefined ? { counterexample: finding.witness } : {}),
      })
    }
    if (receipt && report.findings.length === 0) {
      ctx.proved.push({
        ruleId: code,
        subject: `${first.owner?.kind} router at ${first.owner?.root}${first.owner?.slot ? " " + first.owner.slot : ""}`,
        file: origin.file,
        line: origin.line,
        property: `Route dispatch and declared redirect targets (${routes.length} routes)`,
        level: "static-ir-proved",
        detail: `Checked ${report.stateCount} reachable states of the route matcher and simultaneous registration guards.`,
        receipt,
      })
    }
  }
}
