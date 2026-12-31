// P11 Deep Idiomatic React component and whole-tree verifier entrypoints.
import type { VcCache } from "../cache"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { checkAsyncAndStrictMode, checkBatchedLostUpdates, checkDependencySoundness, checkEffectTermination, checkHookInvariance, checkRefsAndSyncStore } from "./checks"
import { lowerReactModule } from "./lower"
import type { LoweredReactComponent, ReactFinding, ReactTreeOptions, ReactTreeReport, ReactVerificationReport, ReactVerifyOptions } from "./types"

export type {
  EffectTerminationLattice,
  HookSummary,
  ReactEffectKind,
  ReactFinding,
  ReactFindingCode,
  ReactTreeComponentSource,
  ReactTreeOptions,
  ReactTreeReport,
  ReactVerificationReport,
  ReactVerifyOptions,
} from "./types"

const DEFAULT_REACT_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Third-party hook internals",
    reason: "Opaque hooks are modeled only through caller-supplied hookSummaries (fail-closed when omitted).",
    mitigation: "Provide declarative hookSummaries or test runtime behavior with the browser oracle.",
  },
  {
    surface: "Dynamic runtime children and lazy bundles",
    reason: "Dynamic children props and React.lazy boundaries cannot be resolved purely statically.",
    mitigation: "Verify composed routes under @ontoapp/screenproof/browser.",
  },
]

const verifyLoweredComponent = async (comp: LoweredReactComponent, opts: ReactVerifyOptions & { readonly cache?: VcCache }): Promise<ReactVerificationReport> => {
  const findings: ReactFinding[] = []
  const receipts: EngineReceipt[] = []
  findings.push(...checkHookInvariance(comp))
  const batchRes = await checkBatchedLostUpdates(comp, {
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.skipSmt !== undefined ? { skipSmt: opts.skipSmt } : {}),
  })
  findings.push(...batchRes.findings)
  receipts.push(...batchRes.receipts)
  findings.push(...checkDependencySoundness(comp))
  findings.push(...checkAsyncAndStrictMode(comp))
  const termRes = await checkEffectTermination(comp, {
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ...(opts.maxBmcDepth !== undefined ? { maxBmcDepth: opts.maxBmcDepth } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.skipSmt !== undefined ? { skipSmt: opts.skipSmt } : {}),
  })
  findings.push(...termRes.findings)
  receipts.push(...termRes.receipts)
  findings.push(...checkRefsAndSyncStore(comp))

  // Check list keys local to component JSX
  for (const el of comp.jsxElements) {
    if (el.insideMap && (!el.hasKey || el.keyIsIndex)) {
      findings.push({
        code: "unstable-list-key",
        severity: el.hasKey ? "warning" : "error",
        component: comp.name,
        line: el.line,
        level: "static-ir-proved",
        message: el.hasKey
          ? `List item <${el.tag}> uses array index as React key, which corrupts state on reorder.`
          : `List item <${el.tag}> inside .map() is missing a stable React key prop.`,
      })
    }
  }

  const hasError = findings.some((f) => f.severity === "error")
  const hasInconclusive = findings.some((f) => f.severity === "inconclusive")
  const proofLevel: ProofLevel = receipts.length > 0 ? "smt-proved" : termRes.lattice.level === "bounded-model-checked" ? "bounded-model-checked" : "static-ir-proved"

  return {
    ok: !hasError,
    inconclusive: hasInconclusive,
    component: comp.name,
    proofLevel,
    effectsUsed: [...comp.effectsUsed],
    termination: termRes.lattice,
    findings,
    receipts,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

/**
 * Verify a single React `.tsx` component against the P11 closed abstract effect algebra.
 * Lowers hooks, async CPS points, refs, sync stores, and effect termination obligations.
 */
const SOLID_IMPORT_RE = /\bfrom\s+["']solid-js(?:\/[^"']*)?["']|\bimport\s+["']solid-js(?:\/[^"']*)?["']/
const REACT_IMPORT_RE = /\bfrom\s+["'](?:react|react-dom|react-native|preact)(?:\/[^"']*)?["']/
const isNonReactJsxModule = (source: string): boolean => SOLID_IMPORT_RE.test(source) && !REACT_IMPORT_RE.test(source)

export const verifyReactComponent = async (
  source: string,
  opts: ReactVerifyOptions & { readonly cache?: VcCache; readonly sourceFile?: import("typescript").SourceFile } = {}
): Promise<ReactVerificationReport> => {
  if (isNonReactJsxModule(source)) {
    return {
      ok: true,
      inconclusive: false,
      component: opts.fileName ?? "component.tsx",
      proofLevel: "static-ir-proved",
      effectsUsed: [],
      termination: { status: "proved", reason: "acyclic", level: "static-ir-proved" },
      findings: [],
      receipts: [],
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }
  const lowered = await lowerReactModule(source, opts.fileName ?? "component.tsx", opts.hookSummaries ?? {}, opts.sourceFile)
  if (lowered.unsupported.length > 0 || lowered.components.length === 0) {
    const reason = lowered.unsupported[0] ?? "No React component found in source"
    return {
      ok: false,
      inconclusive: true,
      component: opts.fileName ?? "component.tsx",
      proofLevel: "static-ir-proved",
      effectsUsed: [],
      termination: { status: "inconclusive", reason: "unresolved-cycle", level: "bounded-model-checked", cycle: [] },
      findings: [
        {
          code: "opaque-hook-unmodeled",
          severity: "inconclusive",
          component: opts.fileName ?? "component.tsx",
          line: 1,
          level: "static-ir-proved",
          message: reason,
        },
      ],
      receipts: [],
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }
  if (lowered.components.length === 1) return verifyLoweredComponent(lowered.components[0]!, opts)
  const reports: ReactVerificationReport[] = []
  for (const comp of lowered.components) reports.push(await verifyLoweredComponent(comp, opts))
  const findings = reports.flatMap((r) => r.findings)
  const receipts = reports.flatMap((r) => r.receipts)
  const effectsUsed = [...new Set(reports.flatMap((r) => r.effectsUsed))]
  const failRep = reports.find((r) => r.termination.status === "fail")
  const incRep = reports.find((r) => r.termination.status === "inconclusive")
  const firstRep = reports[0]
  const termination = failRep?.termination ??
    incRep?.termination ??
    firstRep?.termination ?? { status: "proved" as const, reason: "acyclic" as const, level: "static-ir-proved" as const }
  const proofLevel: ProofLevel = receipts.length > 0 ? "smt-proved" : reports.some((r) => r.proofLevel === "bounded-model-checked") ? "bounded-model-checked" : "static-ir-proved"
  return {
    ok: !findings.some((f) => f.severity === "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    component: reports.map((r) => r.component).join(", "),
    proofLevel,
    effectsUsed,
    termination,
    findings,
    receipts,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

/**
 * Verify a composed tree of React components for Provider dominance, parent `key` composition,
 * dynamic `children`/`React.lazy` boundary honesty (`oracle-checked`), and per-component P11 proofs.
 */
export const verifyReactTree = async (opts: ReactTreeOptions & { readonly cache?: VcCache }): Promise<ReactTreeReport> => {
  const byName = new Map<string, LoweredReactComponent>()
  const reports: ReactVerificationReport[] = []
  const treeFindings: ReactFinding[] = []
  let hasDynamicBoundary = false

  for (const entry of opts.components) {
    const lowered = await lowerReactModule(entry.source, entry.fileName ?? `${entry.name}.tsx`, opts.hookSummaries ?? {})
    for (const comp of lowered.components) {
      byName.set(comp.name, comp)
      reports.push(
        await verifyLoweredComponent(comp, {
          ...(entry.fileName !== undefined ? { fileName: entry.fileName } : {}),
          ...(opts.hookSummaries !== undefined ? { hookSummaries: opts.hookSummaries } : {}),
          ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
          ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
          ...(opts.skipSmt !== undefined ? { skipSmt: opts.skipSmt } : {}),
        })
      )
    }
  }

  const root = byName.get(opts.rootComponent)
  if (root === undefined) {
    treeFindings.push({
      code: "dynamic-tree-boundary",
      severity: "inconclusive",
      component: opts.rootComponent,
      line: 1,
      level: "oracle-checked",
      message: `Root component "${opts.rootComponent}" not found in supplied tree components.`,
    })
    return {
      ok: true,
      inconclusive: true,
      rootComponent: opts.rootComponent,
      proofLevel: "oracle-checked",
      components: reports,
      findings: treeFindings,
      trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
    }
  }

  const walkDominance = (comp: LoweredReactComponent, activeProviders: ReadonlySet<string>, stack: ReadonlySet<string>): void => {
    if (stack.has(comp.name)) return
    const nextStack = new Set(stack)
    nextStack.add(comp.name)

    if (comp.hasDynamicChildren || comp.hasLazyChild) {
      hasDynamicBoundary = true
      treeFindings.push({
        code: "dynamic-tree-boundary",
        severity: "inconclusive",
        component: comp.name,
        line: comp.line,
        level: "oracle-checked",
        message: comp.hasLazyChild
          ? `Component "${comp.name}" uses React.lazy; subtree dominance downgraded to oracle-checked.`
          : `Component "${comp.name}" renders dynamic children; subtree dominance downgraded to oracle-checked.`,
      })
    }

    for (const ctx of comp.contextVars) {
      if (!activeProviders.has(ctx.contextName)) {
        treeFindings.push({
          code: "missing-context-provider",
          severity: "error",
          component: comp.name,
          line: ctx.line,
          level: "static-ir-proved",
          message: `Component "${comp.name}" calls useContext(${ctx.contextName}) without an enclosing <${ctx.contextName}.Provider> on this render path.`,
          counterexample: `${[...nextStack].join(" -> ")} lacks <${ctx.contextName}.Provider>`,
        })
      }
    }

    // Determine providers enclosing each JSX node
    const providersForNode = (idx: number): ReadonlySet<string> => {
      let provided: Set<string> | undefined
      let cur = idx
      while (cur >= 0) {
        const node = comp.jsxElements[cur]
        if (node === undefined) break
        if (node.isProvider && node.contextName !== undefined) {
          provided ??= new Set(activeProviders)
          provided.add(node.contextName)
        }
        cur = node.parentIndex
      }
      return provided ?? activeProviders
    }

    for (const el of comp.jsxElements) {
      const childComp = byName.get(el.tag)
      if (childComp === undefined) continue
      walkDominance(childComp, providersForNode(el.parentIndex), nextStack)
    }
  }

  walkDominance(root, new Set<string>(), new Set<string>())

  const allFindings = [...reports.flatMap((r) => r.findings), ...treeFindings]
  const ok = !allFindings.some((f) => f.severity === "error")
  const inconclusive = allFindings.some((f) => f.severity === "inconclusive")
  const proofLevel: ProofLevel = hasDynamicBoundary ? "oracle-checked" : "static-ir-proved"

  return {
    ok,
    inconclusive,
    rootComponent: opts.rootComponent,
    proofLevel,
    components: reports,
    findings: allFindings,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}
