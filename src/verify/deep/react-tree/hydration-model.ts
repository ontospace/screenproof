import { runRenderSmt2 } from "../../hydration/node-smt"
import { analyzeHydration, type HydrationFinding } from "../../hydration/portable"
import type { TsNode } from "../../ast-utils"
import type { DeepEvidence } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import type { RootEnvironment } from "./runtime"

const HYDRATION = "react-hydration-nondeterministic-render"

// Locations come from the render IR. Resolve them in the shared program so
// multiple observations in a component keep distinct source nodes.
const sourceNode = (origin: RootEnvironment, finding: HydrationFinding): TsNode => {
  const file = origin.rt.program.getSourceFile(finding.file)
  if (!file) return origin.rt.component.node
  const anchor = Number(finding.siteKey?.slice(finding.siteKey.lastIndexOf(":") + 1))
  const start = Number.isSafeInteger(anchor) ? anchor : file.getLineStarts()[finding.line - 1]
  if (start === undefined) return file
  let node: TsNode = file
  const visit = (n: TsNode): void => {
    if (n.getFullStart() > start || n.getEnd() <= start) return
    node = n
    origin.rt.program.ts.forEachChild(n, visit)
  }
  visit(file)
  return node
}

const expressionOf = (origin: RootEnvironment) => {
  const { ts } = origin.rt.program
  const mounted = origin.element?.node
  const expr = mounted && ts.isJsxOpeningElement(mounted) && ts.isJsxElement(mounted.parent) ? mounted.parent : mounted
  return expr && (ts.isJsxElement(expr) || ts.isJsxSelfClosingElement(expr) || ts.isCallExpression(expr)) ? expr : undefined
}

const checkHydration = async (origin: RootEnvironment, evidence: DeepEvidence, opts: ReactTreeDeepOptions, server?: RootEnvironment): Promise<void> => {
  if (!origin.server || opts.renderEnvironment === "server") return
  const { program, component } = origin.rt
  const site = component.node
  const root = expressionOf(origin),
    initial = server && expressionOf(server)
  if ((origin.element && !root) || (server && !initial)) {
    evidence.incomplete(HYDRATION, site, component.name, "The host entry is missing its JSX render expression.")
    return
  }
  const file = (root ?? site).getSourceFile()
  const report = await analyzeHydration("deep/react/react-hydration-nondeterministic-render", file.text, {
    fileName: file.fileName,
    sourceFile: file,
    program,
    entryPoints: [component.name],
    runZ3Smt2: runRenderSmt2,
    ...(root ? { mountExpression: root } : {}),
    ...(initial ? { serverMountExpression: initial } : {}),
    ...(opts.signal ? { signal: opts.signal } : {}),
    ...(opts.z3Path ? { z3Path: opts.z3Path } : {}),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache ? { cache: opts.cache } : {}),
  })
  for (const receipt of report.receipts) if (!evidence.receipts.includes(receipt)) evidence.receipts.push(receipt)
  for (const issue of report.inconclusive) evidence.incomplete(HYDRATION, site, component.name, issue.reason)
  for (const finding of report.findings) {
    if (finding.code === "hydration-invalid-html-nesting") continue
    const node = sourceNode(origin, finding)
    if (finding.level === "unverified" || !finding.counterexample) {
      evidence.incomplete(HYDRATION, node, component.name, finding.message)
      continue
    }
    evidence.violation(HYDRATION, node, component.name, finding.level, {
      message: finding.message,
      counterexample: finding.counterexample,
      severity: finding.severity,
    })
  }
  for (const claim of report.proved) evidence.safe(HYDRATION, site, component.name, claim.level, claim.detail, claim.property)
}

// Pair only unambiguous renderer sites. The same component mounted at two
// distinct roots need not receive the same props.
export const checkHydrationRoots = async (roots: readonly RootEnvironment[], evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  if (opts.renderEnvironment === "server") return
  const sameType = (a: RootEnvironment, b: RootEnvironment) => a.closure.node === b.closure.node
  for (const origin of roots) {
    if (!origin.server) continue
    const servers = roots.filter((r) => r.renderer === "server" && sameType(origin, r))
    const clients = roots.filter((r) => r.renderer === "hydrate" && sameType(origin, r))
    // A fresh createRoot replaces existing markup. It has no hydration
    // relation to a server export, even if both render the same component.
    const fresh = roots.some((r) => r.renderer === "client" && sameType(origin, r))
    if (origin.renderer === "server" && (clients.length || fresh || opts.renderEnvironment !== "both")) continue
    if (origin.renderer === "hydrate" && servers.length) {
      if (servers.length !== 1 || clients.length !== 1) {
        evidence.incomplete(
          HYDRATION,
          origin.element?.node ?? origin.rt.component.node,
          origin.rt.component.name,
          "Multiple mounts of the same component need a unique server and hydration pairing."
        )
        continue
      }
      await checkHydration(origin, evidence, opts, servers[0])
    } else await checkHydration(origin, evidence, opts)
  }
}
