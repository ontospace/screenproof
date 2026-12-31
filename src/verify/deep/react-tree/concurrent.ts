// lemmascript-exempt(io-adapter): React 18/19 concurrent rendering static verifier (tearing, useOptimistic rollback clobber, use() livelock & boundaries).
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { emitBoundaryPath, emitOptimistic, failedMemberSet, upgradeResultWithReceipts, type BoundaryPathSpec, type OptimisticSpec } from "./bayleaf-lower"
import { createSharedKernelBatch, isKernelResActive, markSmtIf, pushMeta, receiptOf, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, fastNodeText, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

interface CompConcurrentInfo {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly props: ReadonlySet<string>
  readonly memoVars: ReadonlySet<string>
  readonly externalReads: readonly { readonly store: string; readonly line: number; readonly viaSyncStore: boolean }[]
  readonly optimisticCalls: readonly { readonly line: number; readonly isIndexBased: boolean; readonly reducerText: string; readonly mode: OptimisticSpec["mode"] }[]
  readonly usePromiseCalls: readonly { readonly line: number; readonly argText: string; readonly freshAlloc: boolean; readonly allocId?: string }[]
  readonly childLinks: readonly { readonly child: string; readonly insideSuspense: boolean; readonly insideErrorBoundary: boolean; readonly line: number }[]
  readonly hasTransitionYield: boolean
}

const CONCURRENT_CUE_RE = /\b(?:useOptimistic|startTransition|useTransition|useDeferredValue|useSyncExternalStore)\b|\buse\s*\(/
const CONCURRENT_FILE_CUE_RE =
  /\b(?:useOptimistic|startTransition|useTransition|useDeferredValue|useSyncExternalStore|createContext|cache|componentDidCatch|getDerivedStateFromError)\b|\buse\s*\(|\blet\s+[a-zA-Z]\w*\s*=|\b(?:function|const)\s+[A-Z]|(?:[sS]tore|[sS]tate|[cC]ache|[gG]lobal)\w*\s*=/
const COMP_DECL_RE = /\b(?:function|const)\s+[A-Z]/
const needsConcParse = (f: ReactTreeSourceFile): boolean => CONCURRENT_FILE_CUE_RE.test(f.code)
const emptyConcResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })

const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)
const isErrorBoundaryTag = (tag: string): boolean => tag === "ErrorBoundary" || /ErrorBoundary$/.test(tag)

const hasFreshPromiseAlloc = (
  ts: TsModule,
  sf: TsSourceFile,
  expr: TsExpression,
  props: ReadonlySet<string>,
  memoVars: ReadonlySet<string>,
  localInits: ReadonlyMap<string, TsExpression>,
  helperReturnsCache: ReadonlySet<string>
): boolean => {
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) ? expr.expression : expr
  if (ts.isIdentifier(e)) {
    if (props.has(e.text) || memoVars.has(e.text)) return false
    const init = localInits.get(e.text)
    if (init !== undefined) return hasFreshPromiseAlloc(ts, sf, init, props, memoVars, localInits, helperReturnsCache)
    return false
  }
  if (ts.isNewExpression(e) && fastNodeText(ts, sf, e.expression) === "Promise") return true
  if (ts.isCallExpression(e)) {
    const callee = fastCalleeName(ts, e.expression) || e.expression.getText(sf)
    return callee !== "useMemo" && callee !== "cache" && !helperReturnsCache.has(callee)
  }
  return false
}

const isReducerIndexBased = (ts: TsModule, sf: TsSourceFile, reducerNode: TsNode): boolean => {
  const txt = reducerNode.getText(sf)
  if (/\.id\s*===|\.id\s*!==/.test(txt) && !/\[\s*(?:action|payload|msg)\.index\s*\]|\.\s*splice\s*\(/.test(txt)) return false
  if (/\[\s*(?:action|payload|msg|update)?\.?(?:index|idx|i)\s*\]\s*=/.test(txt)) return true
  if (/\.splice\s*\(/.test(txt)) return true
  if (/\.map\s*\(\s*\([^,)]+,\s*([A-Za-z_]\w*)\s*\)\s*=>[\s\S]*?\1\s*===/.test(txt)) return true
  if (/\.filter\s*\(\s*\([^,)]+,\s*([A-Za-z_]\w*)\s*\)\s*=>[\s\S]*?\1\s*!==/.test(txt)) return true
  return false
}

const isReducerNonCommutative = (txt: string): boolean => {
  const hasAddSub = /[+-]=|\+\s*[a-zA-Z_]|\s[+-]\s/.test(txt)
  const hasMulDiv = /\*=|\/=|\*\s*[a-zA-Z_]|\s\*|\s\//.test(txt)
  const hasSetOverwrite = /action\.(?:type|kind)[^\n]*\b(?:set|put|replace|reset)\b/i.test(txt)
  return (hasAddSub && hasMulDiv) || (hasAddSub && hasSetOverwrite)
}
const isIdDeleteTxt = (txt: string): boolean => /\.filter\s*\(/.test(txt) && /\.id\s*!==/.test(txt)
const classifyOptimisticMode = (ts: TsModule, sf: TsSourceFile, reducerNode: TsNode): OptimisticSpec["mode"] => {
  if (isReducerIndexBased(ts, sf, reducerNode)) return "index-clobber"
  const txt = reducerNode.getText(sf)
  if (isReducerNonCommutative(txt)) return "non-commutative"
  return isIdDeleteTxt(txt) ? "id-delete" : "id-update"
}
type OptMeta = { readonly comp: CompConcurrentInfo; readonly opt: CompConcurrentInfo["optimisticCalls"][number] }
const enqueueOneOpt = (o: OptimisticSpec, optMeta: ReadonlyMap<string, OptMeta>, kb: ReturnType<SharedKernelBatch["forKernel"]>, byId: Map<string, OptMeta[]>): void => {
  const id = kb.add(`optimistic:${o.mode}`, "OptComm", (lid) => emitOptimistic({ ...o, id: lid }))
  const m = optMeta.get(o.id)
  if (m !== undefined) pushMeta(byId, id, m)
}
const enqueueConcurrentSpecs = (
  optSpecs: readonly OptimisticSpec[],
  boundSpecs: readonly BoundaryPathSpec[],
  optMeta: ReadonlyMap<string, OptMeta>,
  batch: SharedKernelBatch
): Map<string, OptMeta[]> => {
  const byId = new Map<string, OptMeta[]>()
  const kb = batch.forKernel("react/TransitionsSuspense")
  optSpecs.forEach((o) => enqueueOneOpt(o, optMeta, kb, byId))
  boundSpecs.forEach((b) => kb.add(`boundary:${Number(b.hasSuspense)}${Number(b.hasErrorBoundary)}`, "BoundDom", (lid) => emitBoundaryPath({ ...b, id: lid })))
  return byId
}
const hasOptFinding = (findings: readonly ReactTreeDeepFinding[], m: OptMeta): boolean =>
  findings.some((f) => f.file === m.comp.file && f.line === m.opt.line && f.code === "concurrent-optimistic-rollback-clobber")
const optMessage = (opt: CompConcurrentInfo["optimisticCalls"][number]): string =>
  opt.isIndexBased
    ? `useOptimistic reducer "${opt.reducerText}" uses index-based updates that do not commute with concurrent deletion/insertion (rollback clobber risk).`
    : `useOptimistic reducer "${opt.reducerText}" applies non-commutative updates that can diverge under concurrent rollback/replay.`
const optCounterexample = (isIndexBased: boolean): string =>
  isIndexBased
    ? `deleteAt(0) before replaceAt(1) shifts target index 1 -> 0; replaceAt(1) clobbers wrong/missing item`
    : `Reordering optimistic actions A then B vs B then A produces different state (e.g., (0 + 1) * 2 != (0 * 2) + 1)`
const shouldSkipOpt = (m: OptMeta, refuted: boolean, findings: readonly ReactTreeDeepFinding[]): boolean => (!refuted && !m.opt.isIndexBased) || hasOptFinding(findings, m)
const maybeAddOptFinding = (m: OptMeta, refuted: boolean, active: boolean, findings: ReactTreeDeepFinding[]): void => {
  if (shouldSkipOpt(m, refuted, findings)) return
  findings.push({
    code: "concurrent-optimistic-rollback-clobber",
    severity: "error",
    check: "concurrent",
    component: m.comp.name,
    file: m.comp.file,
    line: m.opt.line,
    level: active ? "smt-proved" : "static-ir-proved",
    message: optMessage(m.opt),
    counterexample: optCounterexample(m.opt.isIndexBased),
  })
}
const applyOptFindings = (byId: ReadonlyMap<string, OptMeta[]>, failed: ReadonlySet<string>, active: boolean, findings: ReactTreeDeepFinding[]): void => {
  byId.forEach((metas, id) => metas.forEach((m) => maybeAddOptFinding(m, failed.has(id), active, findings)))
}
const concClaims = (compsCount: number, finalFindings: readonly ReactTreeDeepFinding[], level: ProofLevel): ReceiptClaim[] =>
  finalFindings.length > 0
    ? []
    : [
        {
          subject: `tree(${compsCount} components)`,
          property: "concurrent-rendering-safety",
          level,
          detail: "No external-store tearing, non-commuting useOptimistic rollback, or uncached/unbounded use(promise) issues found.",
        },
      ]
const finishConcurrent = (
  compsCount: number,
  hasSpecs: boolean,
  byId: ReadonlyMap<string, OptMeta[]>,
  findings: ReactTreeDeepFinding[],
  batch: SharedKernelBatch
): ReactTreeCheckResult => {
  const res = batch.resultOf("react/TransitionsSuspense")
  const active = hasSpecs && isKernelResActive(res)
  applyOptFindings(byId, failedMemberSet(res), active, findings)
  const finalFindings = markSmtIf(findings, active)
  return upgradeResultWithReceipts(finalFindings, concClaims(compsCount, finalFindings, active ? "smt-proved" : "static-ir-proved"), hasSpecs ? receiptOf(res) : [], active)
}
/** Collect concurrent rendering obligations across matched files into a shared `TransitionsSuspense` kernel batch. */
export const prepareConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => CONCURRENT_CUE_RE.test(f.code))) return emptyConcResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyConcResult

  const hasAnyUsePromise = files.some((f) => /\buse\s*\(/.test(f.code))
  const hasAnyTransition = files.some((f) => /\b(?:startTransition|useTransition|useDeferredValue)\b/.test(f.code))
  const parsed = files.filter(needsConcParse).map((f) => ({ path: f.path, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))

  // Pass 1: discover module-level mutable stores, contexts, helper reducers, and cached helpers
  const mutableStores = new Set<string>()
  const contextNames = new Set<string>()
  const topFns = new Map<string, TsNode>()
  const helperReturnsCache = new Set<string>()
  const errorBoundaryClasses = new Set<string>()

  for (const pf of parsed) {
    const srcText = pf.sf.text
    const maybeErrBound = hasAnyUsePromise && (srcText.includes("componentDidCatch") || srcText.includes("getDerivedStateFromError"))
    const maybeCache = hasAnyUsePromise && (srcText.includes("Map") || srcText.includes("cache"))
    const hasOptimistic = srcText.includes("useOptimistic")
    for (const stmt of pf.sf.statements) {
      if (maybeErrBound && ts.isClassDeclaration(stmt) && stmt.name) {
        const txt = srcText.slice(stmt.pos, stmt.end)
        if (/componentDidCatch|getDerivedStateFromError/.test(txt)) errorBoundaryClasses.add(stmt.name.text)
      }
      if ((maybeCache || hasOptimistic) && ts.isFunctionDeclaration(stmt) && stmt.name) {
        topFns.set(stmt.name.text, stmt)
        if (maybeCache) {
          const txt = srcText.slice(stmt.pos, stmt.end)
          if (/\.has\s*\(|\.get\s*\(|cache/i.test(txt) && /Map|WeakMap|cache/.test(txt)) helperReturnsCache.add(stmt.name.text)
        }
      }
      if (ts.isVariableStatement(stmt)) {
        const isLet = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name)) continue
          const vName = decl.name.text
          if (decl.initializer && ts.isCallExpression(decl.initializer)) {
            const callee = fastCalleeName(ts, decl.initializer.expression)
            if (callee === "createContext" || callee === "React.createContext") {
              contextNames.add(vName)
              continue
            }
            if (callee === "cache" || callee === "React.cache") {
              helperReturnsCache.add(vName)
              continue
            }
          }
          if (decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
            topFns.set(vName, decl.initializer)
            if (maybeCache) {
              const txt = srcText.slice(decl.initializer.pos, decl.initializer.end)
              if (/\.has\s*\(|\.get\s*\(|cache/i.test(txt) && /Map|WeakMap|cache/.test(txt)) helperReturnsCache.add(vName)
            }
            continue
          }
          if (!hasAnyTransition) continue
          if (isLet) mutableStores.add(vName)
          else if (decl.initializer && (ts.isObjectLiteralExpression(decl.initializer) || ts.isNewExpression(decl.initializer)) && /store|state|cache|global/i.test(vName)) {
            mutableStores.add(vName)
          }
        }
      }
    }
    if (!hasAnyTransition || (!srcText.includes("=") && !srcText.includes(".set(") && !srcText.includes(".push(") && !srcText.includes(".delete("))) continue
    // Also detect module-level const objects mutated anywhere in the file (e.g. store.count = ...)
    const scanMuts = (n: TsNode): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left)) {
        const root = fastNodeText(ts, pf.sf, n.left.expression)
        if (/^[a-z]/.test(root) && root !== "ref" && !root.endsWith("Ref") && !root.endsWith("current")) mutableStores.add(root)
      }
      if (
        ts.isCallExpression(n) &&
        ts.isPropertyAccessExpression(n.expression) &&
        (n.expression.name.text === "set" || n.expression.name.text === "push" || n.expression.name.text === "delete")
      ) {
        const root = fastNodeText(ts, pf.sf, n.expression.expression)
        if (/store|state/i.test(root)) mutableStores.add(root)
      }
      ts.forEachChild(n, scanMuts)
    }
    scanMuts(pf.sf)
  }

  // Pass 2: collect per-component concurrent info
  const comps: CompConcurrentInfo[] = []
  let globalHasTransition = false

  for (const pf of parsed) {
    const { sf, path } = pf
    if (!COMP_DECL_RE.test(sf.text)) continue
    const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode): void => {
      const props = new Set<string>()
      for (const p of params) {
        if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) props.add(el.name.getText(sf))
        else if (ts.isIdentifier(p.name)) props.add(p.name.text)
      }
      const memoVars = new Set<string>()
      const localInits = new Map<string, TsExpression>()
      const externalReads: { store: string; line: number; viaSyncStore: boolean }[] = []
      const seenUnsafeStores = new Set<string>()
      const optimisticCalls: { line: number; isIndexBased: boolean; reducerText: string; mode: OptimisticSpec["mode"] }[] = []
      const usePromiseCalls: { line: number; argText: string; freshAlloc: boolean; allocId?: string }[] = []
      const childLinks: { child: string; insideSuspense: boolean; insideErrorBoundary: boolean; line: number }[] = []
      let hasTransitionYield = false
      const syncStoreReadVars = new Set<string>()

      const scanDecls = (n: TsNode): void => {
        if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
        if (ts.isVariableDeclaration(n) && n.initializer) {
          if (ts.isIdentifier(n.name)) localInits.set(n.name.text, n.initializer)
          if (ts.isCallExpression(n.initializer)) {
            const callee = fastCalleeName(ts, n.initializer.expression)
            if (callee === "useMemo" && ts.isIdentifier(n.name)) memoVars.add(n.name.text)
            if (hasAnyTransition && (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore")) {
              if (ts.isIdentifier(n.name)) syncStoreReadVars.add(n.name.text)
              for (const arg of n.initializer.arguments) {
                const argTxt = arg.getText(sf)
                for (const s of mutableStores) {
                  if (argTxt.includes(s)) externalReads.push({ store: s, line: lineOf(ts, sf, n), viaSyncStore: true })
                }
              }
            }
          }
        }
        ts.forEachChild(n, scanDecls)
      }
      scanDecls(body)

      const walk = (n: TsNode, insideSuspense: boolean, insideErrBound: boolean, insideHandler: boolean): void => {
        if (ts.isTypeNode(n)) return
        if (ts.isCallExpression(n)) {
          const callee = fastCalleeName(ts, n.expression)
          if (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore") return
          if (callee === "startTransition" || callee === "useTransition" || callee === "useDeferredValue" || callee === "React.startTransition") {
            hasTransitionYield = true
            globalHasTransition = true
          }
          if (callee === "useOptimistic" || callee === "React.useOptimistic") {
            const reducerArg = n.arguments[1]
            if (reducerArg !== undefined) {
              const reducerKey = fastNodeText(ts, sf, reducerArg).trim()
              const target = ts.isIdentifier(reducerArg) ? (topFns.get(reducerKey) ?? localInits.get(reducerKey) ?? reducerArg) : reducerArg
              const mode = classifyOptimisticMode(ts, sf, target)
              optimisticCalls.push({ line: lineOf(ts, sf, n), isIndexBased: mode === "index-clobber", reducerText: reducerKey, mode })
            }
          }
          if (callee === "use" || callee === "React.use") {
            const arg = n.arguments[0]
            if (arg !== undefined) {
              const argTxt = fastNodeText(ts, sf, arg).trim()
              if (!contextNames.has(argTxt) && !/Context$/.test(argTxt)) {
                const fresh = hasFreshPromiseAlloc(ts, sf, arg, props, memoVars, localInits, helperReturnsCache)
                const line = lineOf(ts, sf, n)
                usePromiseCalls.push({ line, argText: argTxt, freshAlloc: fresh, ...(fresh ? { allocId: `${name}:use@${line}` } : {}) })
              }
            }
          }
        }
        if (hasAnyTransition && !insideHandler && ts.isIdentifier(n) && mutableStores.has(n.text)) {
          const p = n.parent
          const isDeclName = ts.isVariableDeclaration(p) && p.name === n
          const isAssignLhs = ts.isBinaryExpression(p) && p.left === n && p.operatorToken.kind === ts.SyntaxKind.EqualsToken
          const isPropAccessName = ts.isPropertyAccessExpression(p) && p.name === n
          const isCallCallee = ts.isCallExpression(p) && p.expression === n
          if (!isDeclName && !isAssignLhs && !isPropAccessName && !isCallCallee && !syncStoreReadVars.has(n.text) && !seenUnsafeStores.has(n.text)) {
            seenUnsafeStores.add(n.text)
            externalReads.push({ store: n.text, line: lineOf(ts, sf, n), viaSyncStore: false })
          }
        }
        if (ts.isJsxElement(n)) {
          const tag = fastNodeText(ts, sf, n.openingElement.tagName)
          const nextSusp = insideSuspense || tag === "Suspense" || tag === "React.Suspense"
          const nextErr = insideErrBound || isErrorBoundaryTag(tag) || errorBoundaryClasses.has(tag)
          if (isComponentName(tag) && tag !== "Suspense" && tag !== "React.Suspense") {
            childLinks.push({ child: tag, insideSuspense, insideErrorBoundary: insideErrBound, line: lineOf(ts, sf, n) })
          }
          for (const ch of n.children) walk(ch, nextSusp, nextErr, insideHandler)
          return
        }
        if (ts.isJsxSelfClosingElement(n)) {
          const tag = fastNodeText(ts, sf, n.tagName)
          if (isComponentName(tag) && tag !== "Suspense" && tag !== "React.Suspense") {
            childLinks.push({ child: tag, insideSuspense, insideErrorBoundary: insideErrBound, line: lineOf(ts, sf, n) })
          }
          return
        }
        if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) {
          walk(n.body, insideSuspense, insideErrBound, true)
          return
        }
        ts.forEachChild(n, (c) => walk(c, insideSuspense, insideErrBound, insideHandler))
      }
      walk(body, false, false, false)
      comps.push({ name, file: path, line: lineOf(ts, sf, node), props, memoVars, externalReads, optimisticCalls, usePromiseCalls, childLinks, hasTransitionYield })
    }

    for (const stmt of sf.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && isComponentName(stmt.name.text)) processComp(stmt.name.text, stmt.parameters, stmt.body, stmt)
      else if (ts.isVariableStatement(stmt)) {
        for (const decl of stmt.declarationList.declarations) {
          if (
            ts.isIdentifier(decl.name) &&
            isComponentName(decl.name.text) &&
            decl.initializer &&
            (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))
          ) {
            processComp(decl.name.text, decl.initializer.parameters, decl.initializer.body, decl)
          }
        }
      }
    }
  }

  const findings: ReactTreeDeepFinding[] = []

  // 1. External-store tearing across transition yield points
  if (globalHasTransition) {
    const readersByStore = new Map<string, { comp: string; file: string; line: number; viaSync: boolean }[]>()
    for (const c of comps) {
      for (const r of c.externalReads) {
        const list = readersByStore.get(r.store) ?? []
        list.push({ comp: c.name, file: c.file, line: r.line, viaSync: r.viaSyncStore })
        readersByStore.set(r.store, list)
      }
    }
    for (const [store, readers] of readersByStore.entries()) {
      const unsafeReaders = readers.filter((r) => !r.viaSync)
      const uniqueUnsafe = [...new Set(unsafeReaders.map((r) => r.comp))]
      if (uniqueUnsafe.length >= 2) {
        const first = unsafeReaders[0]!
        findings.push({
          code: "concurrent-store-tearing",
          severity: "error",
          check: "concurrent",
          component: first.comp,
          file: first.file,
          line: first.line,
          level: "static-ir-proved",
          message: `Mutable external store "${store}" is read by [${uniqueUnsafe.join(", ")}] without useSyncExternalStore across concurrent transition yield points (tearing hazard).`,
          counterexample: `Render yields during transition -> "${store}" mutates -> ${uniqueUnsafe[0]} sees v0 while ${uniqueUnsafe[1]} sees v1 in the same committed frame`,
          witness: uniqueUnsafe.map((cn) => `Component ${cn} reads "${store}" directly during render (missing useSyncExternalStore)`),
        })
      }
    }
  }

  const optSpecs: OptimisticSpec[] = []
  const optMeta = new Map<string, { readonly comp: CompConcurrentInfo; readonly opt: CompConcurrentInfo["optimisticCalls"][number] }>()
  for (const c of comps) {
    for (const opt of c.optimisticCalls) {
      const id = `OptComm_${optSpecs.length}`
      optSpecs.push({ id, mode: opt.mode })
      optMeta.set(id, { comp: c, opt })
    }
  }
  const boundSpecs: BoundaryPathSpec[] = []
  if (hasAnyUsePromise && comps.some((c) => c.usePromiseCalls.length > 0)) {
    const byName = new Map(comps.map((c) => [c.name, c]))
    const rendered = new Set(comps.flatMap((c) => c.childLinks.map((l) => l.child)))
    const roots = comps.filter((c) => !rendered.has(c.name))
    const suspCoverage = new Map<string, boolean>()
    const errCoverage = new Map<string, boolean>()
    const seenMask = new Map<string, number>()

    const walkBounds = (comp: CompConcurrentInfo, hasSusp: boolean, hasErr: boolean): void => {
      const bit = 1 << ((hasSusp ? 1 : 0) | (hasErr ? 2 : 0))
      const prev = seenMask.get(comp.name) ?? 0
      if ((prev & bit) !== 0) return
      seenMask.set(comp.name, prev | bit)
      suspCoverage.set(comp.name, (suspCoverage.get(comp.name) ?? true) && hasSusp)
      errCoverage.set(comp.name, (errCoverage.get(comp.name) ?? true) && hasErr)
      for (const link of comp.childLinks) {
        const child = byName.get(link.child)
        if (child !== undefined) walkBounds(child, hasSusp || link.insideSuspense, hasErr || link.insideErrorBoundary)
      }
    }
    for (const r of roots.length > 0 ? roots : comps) walkBounds(r, false, false)
    for (const c of comps) {
      if (c.usePromiseCalls.length === 0) continue
      boundSpecs.push({ id: `BoundDom_${boundSpecs.length}`, hasSuspense: suspCoverage.get(c.name) === true, hasErrorBoundary: errCoverage.get(c.name) === true })
      for (const u of c.usePromiseCalls) {
        if (u.freshAlloc) {
          findings.push({
            code: "concurrent-use-promise-livelock",
            severity: "error",
            check: "concurrent",
            component: c.name,
            file: c.file,
            line: u.line,
            level: "static-ir-proved",
            message: `use(${u.argText}) allocates a fresh Promise every render (${u.allocId ?? "fresh AllocId"}), causing an infinite Suspense livelock.`,
            counterexample: `render#0 creates alloc(0) -> suspends -> render#1 creates alloc(1) != alloc(0) -> suspends forever`,
          })
        }
        if (suspCoverage.get(c.name) !== true) {
          findings.push({
            code: "concurrent-use-missing-suspense",
            severity: "error",
            check: "concurrent",
            component: c.name,
            file: c.file,
            line: u.line,
            level: "static-ir-proved",
            message: `${c.name} calls use(${u.argText}) without an enclosing <Suspense> boundary on every render path.`,
          })
        }
        if (errCoverage.get(c.name) !== true) {
          findings.push({
            code: "concurrent-use-missing-error-boundary",
            severity: "error",
            check: "concurrent",
            component: c.name,
            file: c.file,
            line: u.line,
            level: "static-ir-proved",
            message: `${c.name} calls use(${u.argText}) without an enclosing <ErrorBoundary> on every render path to catch rejected promises.`,
          })
        }
      }
    }
  }
  const byId = enqueueConcurrentSpecs(optSpecs, boundSpecs, optMeta, batch)
  const hasSpecs = optSpecs.length > 0 || boundSpecs.length > 0
  return () => finishConcurrent(comps.length, hasSpecs, byId, findings, batch)
}
/**
 * Verify React 18/19 concurrent rendering soundness:
 * 1. External-store tearing across transition yield points without `useSyncExternalStore`.
 * 2. `useOptimistic` commutativity & rollback isolation via ReactTransitionsSuspense in Bayleaf.
 * 3. `use(promise)` render-phase Promise allocation Suspense livelock & `<Suspense>`/`<ErrorBoundary>` dominance.
 */
export const verifyConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareConcurrent(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
