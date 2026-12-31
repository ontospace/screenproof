// lemmascript-exempt(io-adapter): Built-in React framework plugin wrapping all 5 React Dafny kernels and deep React tree verification.
import type { ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput, InternalFrameworkVerifyContext } from "../types"

const REACT_TREE_CUE_RE =
  /\b(?:useState|useEffect|useLayoutEffect|useOptimistic|startTransition|useTransition|useDeferredValue|useActionState|useSyncExternalStore|useReducer|useImperativeHandle|useRef|ErrorBoundary|componentDidCatch|flushSync|createContext)\b|<Activity\b|\.Provider\b|\bmemo\s*\(|["']use client["']|["']use server["']/

const isEnabled = (enabled: ReadonlySet<string> | undefined, prefix: string): boolean => {
  if (enabled === undefined) return true
  return [...enabled].some((id) => id === prefix || id === `${prefix}/*` || id.startsWith(`${prefix}/`))
}

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const hasReactCue = (ctx: FrameworkVerifyContext): boolean => isEnabled(ctx.enabledRuleIds, "deep/react") && ctx.tsxFiles.some((f) => REACT_TREE_CUE_RE.test(f.code))

const readCachedAst = (astCache: import("../../verify/ast-utils").SharedAstCache | undefined, path: string): import("typescript").SourceFile | undefined =>
  astCache instanceof Map ? astCache.get(path) : undefined

const attachCachedSourceFile = (
  f: import("../types").FrameworkSourceFile,
  astCache: import("../../verify/ast-utils").SharedAstCache | undefined
): { readonly path: string; readonly code: string; readonly sourceFile?: import("typescript").SourceFile } => {
  const cached = f.sourceFile ?? readCachedAst(astCache, f.path)
  return cached !== undefined ? { path: f.path, code: f.code, sourceFile: cached } : { path: f.path, code: f.code }
}

const makeReactDeepOpts = (ctx: InternalFrameworkVerifyContext) => ({
  timeoutMs: ctx.timeoutMs ?? 4000,
  ...(ctx.astCache !== undefined ? { astCache: ctx.astCache } : {}),
  ...(ctx.cache !== undefined ? { cache: ctx.cache } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.reactTreeGroup !== undefined ? { reactTreeGroup: ctx.reactTreeGroup } : {}),
})

const verifyReact = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { verifyReactTreeDeep } = await import("../../verify/deep/react-tree/index")
  const parsed = ctx.tsxFiles.filter((f) => REACT_TREE_CUE_RE.test(f.code)).map((f) => attachCachedSourceFile(f, ctx.astCache))
  const rep = await verifyReactTreeDeep(parsed, makeReactDeepOpts(ctx))
  const findings: ReceiptFinding[] = rep.findings
    .filter((f) => inScope(f.file, ctx.onlyFiles))
    .map((f) => ({
      severity: f.severity,
      code: `deep/react/${f.code}`,
      location: `${f.file}:${f.line}`,
      message: f.message,
      level: f.level,
      ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
    }))
  return { findings, proved: rep.proved, coveredRuleIds: new Set(["deep/react"]), trustBoundary: rep.trustBoundary }
}

export const reactFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "react",
  displayName: "React 18/19",
  phase: "deep",
  packages: ["react", "react-dom"],
  kernels: [
    { id: "react/UpdateQueue", moduleName: "ReactUpdateQueue" },
    { id: "react/RenderCommit", moduleName: "ReactRenderCommit" },
    { id: "react/ExternalStore", moduleName: "ReactExternalStore" },
    { id: "react/TransitionsSuspense", moduleName: "ReactTransitionsSuspense" },
    { id: "react/ReconcileHydration", moduleName: "ReactReconcileHydration" },
  ],
  rules: [],
  cue: hasReactCue,
  verify: verifyReact,
}
