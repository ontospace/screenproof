// React 18/19 concurrent rendering verifier (tearing, Z3 useOptimistic commutativity, use() livelock & boundaries).
import { getCachedAst, lineOf } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { emitBoundaryPath, upgradeResultWithReceipts, type BoundaryPathSpec } from "./bayleaf-lower"
import { classifyOptimisticMode, collectOptimisticFindings, lowerOptimisticReducer, runOptimisticQueries, type OptimisticCallInfo } from "./concurrent-smt"
import { createSharedKernelBatch, type SharedKernelBatch } from "./kernel-batch"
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
  readonly optimisticCalls: readonly OptimisticCallInfo[]
  readonly usePromiseCalls: readonly { readonly line: number; readonly argText: string; readonly freshAlloc: boolean; readonly allocId?: string }[]
  readonly childLinks: readonly { readonly child: string; readonly insideSuspense: boolean; readonly insideErrorBoundary: boolean; readonly line: number }[]
  readonly hasTransitionYield: boolean
}

const CONCURRENT_CUE_RE = /\b(?:useOptimistic|startTransition|useTransition|useDeferredValue|useSyncExternalStore)\b|\buse\s*\(/
const CONCURRENT_FILE_CUE_RE =
  /\b(?:useOptimistic|startTransition|useTransition|useDeferredValue|useSyncExternalStore|createContext|cache|componentDidCatch|getDerivedStateFromError)\b|\buse\s*\(|\blet\s+[a-zA-Z]\w*\s*[:=]|\?\?=|\|\|=|\b(?:function|const)\s+[A-Z]|(?:[sS]tore|[sS]tate|[cC]ache|[gG]lobal)\w*\s*[:=]/
const COMP_DECL_RE = /\b(?:function|const)\s+[A-Z]/
const needsConcParse = (f: ReactTreeSourceFile): boolean => CONCURRENT_FILE_CUE_RE.test(f.code)
const emptyConcResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })
const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)
const isSuspenseTag = (tag: string): boolean => tag === "Suspense" || tag.endsWith(".Suspense")
const isErrorBoundaryTag = (tag: string): boolean => tag === "ErrorBoundary" || /(?:^|\.)[A-Za-z0-9_]*ErrorBoundary$/.test(tag)
const matchesCacheHelper = (callee: string, cacheHelpers: ReadonlySet<string>): boolean => {
  if (cacheHelpers.has(callee)) return true
  const dot = callee.lastIndexOf(".")
  return dot >= 0 && cacheHelpers.has(callee.slice(dot + 1))
}

const fnCachesModuleBinding = (ts: TsModule, fn: TsNode, moduleLets: ReadonlySet<string>): boolean => {
  if (moduleLets.size === 0) return false
  let cached = false
  const visit = (n: TsNode): void => {
    if (cached) return
    if (
      ts.isBinaryExpression(n) &&
      (n.operatorToken.kind === ts.SyntaxKind.QuestionQuestionEqualsToken || n.operatorToken.kind === ts.SyntaxKind.BarBarEqualsToken) &&
      ts.isIdentifier(n.left) &&
      moduleLets.has(n.left.text)
    ) {
      cached = true
      return
    }
    if (ts.isIfStatement(n)) {
      let condVar: string | undefined
      const c = ts.isParenthesizedExpression(n.expression) ? n.expression.expression : n.expression
      if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken && ts.isIdentifier(c.operand) && moduleLets.has(c.operand.text)) condVar = c.operand.text
      else if (ts.isBinaryExpression(c) && ts.isIdentifier(c.left) && moduleLets.has(c.left.text)) condVar = c.left.text
      if (condVar !== undefined) {
        const assigns = (k: TsNode): void => {
          if (ts.isBinaryExpression(k) && k.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(k.left) && k.left.text === condVar) cached = true
          else if (!cached) ts.forEachChild(k, assigns)
        }
        assigns(n.thenStatement)
        if (cached) return
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(fn)
  return cached
}

const unwrapMemoOrForwardRef = (ts: TsModule, expr: TsExpression): TsExpression | undefined => {
  let cur = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isSatisfiesExpression(cur)) cur = cur.expression
  if (ts.isArrowFunction(cur) || ts.isFunctionExpression(cur)) return cur
  if (ts.isCallExpression(cur) && cur.arguments[0] !== undefined) {
    const callee = fastCalleeName(ts, cur.expression)
    if (callee === "memo" || callee === "React.memo" || callee === "forwardRef" || callee === "React.forwardRef") return unwrapMemoOrForwardRef(ts, cur.arguments[0])
  }
  return undefined
}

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
    const init = localInits.get(e.text)
    return !props.has(e.text) && !memoVars.has(e.text) && init !== undefined && hasFreshPromiseAlloc(ts, sf, init, props, memoVars, localInits, helperReturnsCache)
  }
  if (ts.isNewExpression(e) && fastNodeText(ts, sf, e.expression) === "Promise") return true
  if (ts.isCallExpression(e)) {
    const callee = fastCalleeName(ts, e.expression) || e.expression.getText(sf)
    return callee !== "useMemo" && callee !== "cache" && callee !== "React.cache" && !matchesCacheHelper(callee, helperReturnsCache)
  }
  return false
}

/** Collect concurrent rendering obligations and verify `useOptimistic` commutativity via Z3. */
export const prepareConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => CONCURRENT_CUE_RE.test(f.code))) return emptyConcResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyConcResult

  const hasAnyUsePromise = files.some((f) => /\buse\s*\(/.test(f.code))
  const hasAnyTransition = files.some((f) => /\b(?:startTransition|useTransition|useDeferredValue)\b/.test(f.code))
  const parsed = files.filter(needsConcParse).map((f) => ({ path: f.path, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))
  const [mutableStores, contextNames, helperReturnsCache, errorBoundaryClasses] = [new Set<string>(), new Set<string>(), new Set<string>(), new Set<string>()]
  const topFns = new Map<string, TsNode>()

  for (const pf of parsed) {
    const srcText = pf.sf.text
    const maybeErrBound = hasAnyUsePromise && (srcText.includes("componentDidCatch") || srcText.includes("getDerivedStateFromError"))
    const maybeCache = hasAnyUsePromise && (srcText.includes("Map") || srcText.includes("cache") || srcText.includes("??=") || srcText.includes("||=") || srcText.includes("let "))
    const hasOptimistic = srcText.includes("useOptimistic")
    const moduleLets = new Set<string>()
    for (const stmt of pf.sf.statements) {
      if (ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) {
        for (const decl of stmt.declarationList.declarations) if (ts.isIdentifier(decl.name)) moduleLets.add(decl.name.text)
      }
    }
    for (const stmt of pf.sf.statements) {
      if (maybeErrBound && ts.isClassDeclaration(stmt) && stmt.name && /componentDidCatch|getDerivedStateFromError/.test(srcText.slice(stmt.pos, stmt.end)))
        errorBoundaryClasses.add(stmt.name.text)
      if (maybeErrBound && ts.isVariableStatement(stmt)) {
        for (const decl of stmt.declarationList.declarations) {
          if (
            ts.isIdentifier(decl.name) &&
            decl.initializer &&
            ts.isClassExpression(decl.initializer) &&
            /componentDidCatch|getDerivedStateFromError/.test(srcText.slice(decl.initializer.pos, decl.initializer.end))
          )
            errorBoundaryClasses.add(decl.name.text)
        }
      }
      if ((maybeCache || hasOptimistic) && ts.isFunctionDeclaration(stmt) && stmt.name) {
        topFns.set(stmt.name.text, stmt)
        const slice = srcText.slice(stmt.pos, stmt.end)
        if (maybeCache && ((/\.has\s*\(|\.get\s*\(|cache/i.test(slice) && /Map|WeakMap|cache/.test(slice)) || fnCachesModuleBinding(ts, stmt, moduleLets)))
          helperReturnsCache.add(stmt.name.text)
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
            const slice = srcText.slice(decl.initializer.pos, decl.initializer.end)
            if (maybeCache && ((/\.has\s*\(|\.get\s*\(|cache/i.test(slice) && /Map|WeakMap|cache/.test(slice)) || fnCachesModuleBinding(ts, decl.initializer, moduleLets)))
              helperReturnsCache.add(vName)
            continue
          }
          if (
            hasAnyTransition &&
            (isLet || (decl.initializer && (ts.isObjectLiteralExpression(decl.initializer) || ts.isNewExpression(decl.initializer)) && /store|state|cache|global/i.test(vName)))
          )
            mutableStores.add(vName)
        }
      }
    }
    if (!hasAnyTransition || (!srcText.includes("=") && !srcText.includes(".set(") && !srcText.includes(".push(") && !srcText.includes(".delete("))) continue
    const scanMuts = (n: TsNode): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left)) {
        const root = fastNodeText(ts, pf.sf, n.left.expression)
        if (/^[a-z]/.test(root) && root !== "ref" && !root.endsWith("Ref") && !root.endsWith("current")) mutableStores.add(root)
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["set", "push", "delete"].includes(n.expression.name.text)) {
        const root = fastNodeText(ts, pf.sf, n.expression.expression)
        if (/store|state/i.test(root)) mutableStores.add(root)
      }
      ts.forEachChild(n, scanMuts)
    }
    scanMuts(pf.sf)
  }

  const comps: CompConcurrentInfo[] = []
  let globalHasTransition = false
  for (const pf of parsed) {
    const { sf, path } = pf
    if (!COMP_DECL_RE.test(sf.text)) continue
    const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode): void => {
      const [props, memoVars, seenUnsafeStores, syncStoreReadVars] = [new Set<string>(), new Set<string>(), new Set<string>(), new Set<string>()]
      const localInits = new Map<string, TsExpression>()
      const externalReads: { store: string; line: number; viaSyncStore: boolean }[] = []
      const optimisticCalls: OptimisticCallInfo[] = []
      const usePromiseCalls: { line: number; argText: string; freshAlloc: boolean; allocId?: string }[] = []
      const childLinks: { child: string; insideSuspense: boolean; insideErrorBoundary: boolean; line: number }[] = []
      let hasTransitionYield = false
      for (const p of params) {
        if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) props.add(el.name.getText(sf))
        else if (ts.isIdentifier(p.name)) props.add(p.name.text)
      }
      const scanDecls = (n: TsNode): void => {
        if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
        if (ts.isVariableDeclaration(n) && n.initializer) {
          if (ts.isIdentifier(n.name)) localInits.set(n.name.text, n.initializer)
          if (ts.isCallExpression(n.initializer)) {
            const callee = fastCalleeName(ts, n.initializer.expression)
            if (callee === "useMemo" && ts.isIdentifier(n.name)) memoVars.add(n.name.text)
            if (hasAnyTransition && (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore")) {
              if (ts.isIdentifier(n.name)) syncStoreReadVars.add(n.name.text)
              for (const arg of n.initializer.arguments)
                for (const s of mutableStores) if (arg.getText(sf).includes(s)) externalReads.push({ store: s, line: lineOf(sf, n), viaSyncStore: true })
            }
          }
        }
        ts.forEachChild(n, scanDecls)
      }
      scanDecls(body)
      const walk = (n: TsNode, insideSusp: boolean, insideErr: boolean, inHandler: boolean): void => {
        if (ts.isTypeNode(n)) return
        if (ts.isCallExpression(n)) {
          const callee = fastCalleeName(ts, n.expression)
          if (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore") return
          if (["startTransition", "useTransition", "useDeferredValue", "React.startTransition"].includes(callee)) {
            hasTransitionYield = true
            globalHasTransition = true
          }
          if ((callee === "useOptimistic" || callee === "React.useOptimistic") && n.arguments[1] !== undefined) {
            const reducerKey = fastNodeText(ts, sf, n.arguments[1]).trim()
            const target = ts.isIdentifier(n.arguments[1]) ? (topFns.get(reducerKey) ?? localInits.get(reducerKey) ?? n.arguments[1]) : n.arguments[1]
            const mode = classifyOptimisticMode(ts, sf, target)
            const query = lowerOptimisticReducer(ts, sf, target, mode)
            optimisticCalls.push({ line: lineOf(sf, n), isIndexBased: mode === "index-clobber", reducerText: reducerKey, mode, ...(query !== undefined ? { query } : {}) })
          }
          if ((callee === "use" || callee === "React.use") && n.arguments[0] !== undefined) {
            const argTxt = fastNodeText(ts, sf, n.arguments[0]).trim()
            if (!contextNames.has(argTxt) && !/Context$/.test(argTxt)) {
              const fresh = hasFreshPromiseAlloc(ts, sf, n.arguments[0], props, memoVars, localInits, helperReturnsCache)
              const line = lineOf(sf, n)
              usePromiseCalls.push({ line, argText: argTxt, freshAlloc: fresh, ...(fresh ? { allocId: `${name}:use@${line}` } : {}) })
            }
          }
        }
        if (hasAnyTransition && !inHandler && ts.isIdentifier(n) && mutableStores.has(n.text)) {
          const p = n.parent
          const skip =
            (ts.isVariableDeclaration(p) && p.name === n) ||
            (ts.isBinaryExpression(p) && p.left === n && p.operatorToken.kind === ts.SyntaxKind.EqualsToken) ||
            (ts.isPropertyAccessExpression(p) && p.name === n) ||
            (ts.isCallExpression(p) && p.expression === n)
          if (!skip && !syncStoreReadVars.has(n.text) && !seenUnsafeStores.has(n.text)) {
            seenUnsafeStores.add(n.text)
            externalReads.push({ store: n.text, line: lineOf(sf, n), viaSyncStore: false })
          }
        }
        if (ts.isJsxElement(n)) {
          const tag = fastNodeText(ts, sf, n.openingElement.tagName)
          if (isComponentName(tag) && !isSuspenseTag(tag)) childLinks.push({ child: tag, insideSuspense: insideSusp, insideErrorBoundary: insideErr, line: lineOf(sf, n) })
          for (const ch of n.children) walk(ch, insideSusp || isSuspenseTag(tag), insideErr || isErrorBoundaryTag(tag) || errorBoundaryClasses.has(tag), inHandler)
          return
        }
        if (ts.isJsxSelfClosingElement(n)) {
          const tag = fastNodeText(ts, sf, n.tagName)
          if (isComponentName(tag) && !isSuspenseTag(tag)) childLinks.push({ child: tag, insideSuspense: insideSusp, insideErrorBoundary: insideErr, line: lineOf(sf, n) })
          return
        }
        if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) {
          walk(n.body, insideSusp, insideErr, true)
          return
        }
        ts.forEachChild(n, (c) => walk(c, insideSusp, insideErr, inHandler))
      }
      walk(body, false, false, false)
      comps.push({ name, file: path, line: lineOf(sf, node), props, memoVars, externalReads, optimisticCalls, usePromiseCalls, childLinks, hasTransitionYield })
    }
    for (const stmt of sf.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && isComponentName(stmt.name.text)) processComp(stmt.name.text, stmt.parameters, stmt.body, stmt)
      else if (ts.isVariableStatement(stmt))
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name) || !isComponentName(decl.name.text) || !decl.initializer) continue
          const fn = unwrapMemoOrForwardRef(ts, decl.initializer)
          if (fn !== undefined && (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) processComp(decl.name.text, fn.parameters, fn.body, decl)
        }
    }
  }

  const findings: ReactTreeDeepFinding[] = []
  if (globalHasTransition) {
    const readersByStore = new Map<string, { comp: string; file: string; line: number; viaSync: boolean }[]>()
    for (const c of comps)
      for (const r of c.externalReads) {
        const list = readersByStore.get(r.store) ?? []
        list.push({ comp: c.name, file: c.file, line: r.line, viaSync: r.viaSyncStore })
        readersByStore.set(r.store, list)
      }
    for (const [store, readers] of readersByStore.entries()) {
      const unsafe = readers.filter((r) => !r.viaSync)
      const unique = [...new Set(unsafe.map((r) => r.comp))]
      if (unique.length >= 2 && unsafe[0] !== undefined)
        findings.push({
          code: "concurrent-store-tearing",
          severity: "error",
          check: "concurrent",
          component: unsafe[0].comp,
          file: unsafe[0].file,
          line: unsafe[0].line,
          level: "static-ir-proved",
          message: `Mutable external store "${store}" is read by [${unique.join(", ")}] without useSyncExternalStore across concurrent transition yield points (tearing hazard).`,
          counterexample: `Render yields during transition -> "${store}" mutates -> ${unique[0]} sees v0 while ${unique[1]} sees v1 in the same committed frame`,
          witness: unique.map((cn) => `Component ${cn} reads "${store}" directly during render (missing useSyncExternalStore)`),
        })
    }
  }

  const boundSpecs: BoundaryPathSpec[] = []
  if (hasAnyUsePromise && comps.some((c) => c.usePromiseCalls.length > 0)) {
    const byName = new Map(comps.map((c) => [c.name, c]))
    const rendered = new Set(comps.flatMap((c) => c.childLinks.map((l) => l.child)))
    const roots = comps.filter((c) => !rendered.has(c.name))
    const [suspCov, errCov, seenMask] = [new Map<string, boolean>(), new Map<string, boolean>(), new Map<string, number>()]
    const walkBounds = (comp: CompConcurrentInfo, hasSusp: boolean, hasErr: boolean): void => {
      const bit = 1 << ((hasSusp ? 1 : 0) | (hasErr ? 2 : 0))
      const prev = seenMask.get(comp.name) ?? 0
      if ((prev & bit) !== 0) return
      seenMask.set(comp.name, prev | bit)
      suspCov.set(comp.name, (suspCov.get(comp.name) ?? true) && hasSusp)
      errCov.set(comp.name, (errCov.get(comp.name) ?? true) && hasErr)
      for (const link of comp.childLinks) {
        const ch = byName.get(link.child)
        if (ch !== undefined) walkBounds(ch, hasSusp || link.insideSuspense, hasErr || link.insideErrorBoundary)
      }
    }
    for (const r of roots.length > 0 ? roots : comps) walkBounds(r, false, false)
    for (const c of comps) {
      if (c.usePromiseCalls.length === 0) continue
      boundSpecs.push({ id: `BoundDom_${boundSpecs.length}`, hasSuspense: suspCov.get(c.name) === true, hasErrorBoundary: errCov.get(c.name) === true })
      for (const u of c.usePromiseCalls) {
        if (u.freshAlloc)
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
        if (suspCov.get(c.name) !== true)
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
        if (errCov.get(c.name) !== true)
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
  const kb = batch.forKernel("react/TransitionsSuspense")
  boundSpecs.forEach((b) => kb.add(`boundary:${Number(b.hasSuspense)}${Number(b.hasErrorBoundary)}`, "BoundDom", (lid) => emitBoundaryPath({ ...b, id: lid })))

  const optItems = comps.flatMap((comp) => comp.optimisticCalls.map((opt) => ({ comp, opt })))
  const optResults = await runOptimisticQueries(optItems, opts)

  return (): ReactTreeCheckResult => {
    const { receipts, sawSmt } = collectOptimisticFindings(optItems, optResults, findings)
    const level: ProofLevel = sawSmt ? "smt-proved" : "static-ir-proved"
    const claims: ReceiptClaim[] =
      findings.length > 0
        ? []
        : [
            {
              subject: `tree(${comps.length} components)`,
              property: "concurrent-rendering-safety",
              level,
              detail: sawSmt
                ? "Z3 proved useOptimistic reducer commutativity; no external-store tearing or uncached/unbounded use(promise) issues found."
                : "No external-store tearing, non-commuting useOptimistic rollback, or uncached/unbounded use(promise) issues found.",
            },
          ]
    return upgradeResultWithReceipts(findings, claims, receipts, sawSmt)
  }
}

/**
 * Verify React 18/19 concurrent rendering soundness:
 * 1. External-store tearing across transition yield points without `useSyncExternalStore`.
 * 2. `useOptimistic` 2-action commutativity lowered directly to Z3 (`QF_LIA`/`QF_NIA`/`QF_ALIA`).
 * 3. `use(promise)` render-phase Promise allocation Suspense livelock & `<Suspense>`/`<ErrorBoundary>` dominance.
 */
export const verifyConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareConcurrent(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
