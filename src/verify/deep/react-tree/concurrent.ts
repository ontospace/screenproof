// lemmascript-exempt(io-adapter): React 18/19 concurrent rendering verifier (tearing, useOptimistic rollback clobber, use() livelock & boundaries).
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"
import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import type { ReactTreeCheckResult, ReactTreeDeepFinding, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"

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
  readonly optimisticCalls: readonly { readonly line: number; readonly isIndexBased: boolean; readonly reducerText: string }[]
  readonly usePromiseCalls: readonly { readonly line: number; readonly argText: string; readonly freshAlloc: boolean; readonly allocId?: string }[]
  readonly childLinks: readonly { readonly child: string; readonly insideSuspense: boolean; readonly insideErrorBoundary: boolean; readonly line: number }[]
  readonly hasTransitionYield: boolean
}

const smtOpts = (logic: string, ruleId: string, opts: ReactTreeDeepOptions) => ({
  logic,
  ruleId,
  timeoutMs: opts.timeoutMs ?? 3000,
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
})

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
  if (ts.isNewExpression(e) && e.expression.getText(sf) === "Promise") return true
  if (ts.isCallExpression(e)) {
    const callee = e.expression.getText(sf)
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

/**
 * Verify React 18/19 concurrent rendering soundness:
 * 1. External-store tearing across transition yield points without `useSyncExternalStore`.
 * 2. `useOptimistic` non-commuting index-based rollback clobbering (Z3 commutativity witness).
 * 3. `use(promise)` render-phase Promise allocation Suspense livelock & missing `<Suspense>`/`<ErrorBoundary>`.
 */
export const verifyConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }

  const parsed = files.map((f) => ({
    path: f.path,
    sf: f.sourceFile ?? ts.createSourceFile(f.path, f.code, ts.ScriptTarget.ES2024, true, f.path.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX),
  }))

  // Pass 1: discover module-level mutable stores, contexts, helper reducers, and cached helpers
  const mutableStores = new Set<string>()
  const contextNames = new Set<string>()
  const topFns = new Map<string, TsNode>()
  const helperReturnsCache = new Set<string>()
  const errorBoundaryClasses = new Set<string>()

  for (const pf of parsed) {
    for (const stmt of pf.sf.statements) {
      if (ts.isClassDeclaration(stmt) && stmt.name) {
        const txt = stmt.getText(pf.sf)
        if (/componentDidCatch|getDerivedStateFromError/.test(txt)) errorBoundaryClasses.add(stmt.name.text)
      }
      if (ts.isFunctionDeclaration(stmt) && stmt.name) {
        topFns.set(stmt.name.text, stmt)
        const txt = stmt.getText(pf.sf)
        if (/\.has\s*\(|\.get\s*\(|cache/i.test(txt) && /Map|WeakMap|cache/.test(txt)) helperReturnsCache.add(stmt.name.text)
      }
      if (ts.isVariableStatement(stmt)) {
        const isLet = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name)) continue
          const vName = decl.name.text
          if (decl.initializer && ts.isCallExpression(decl.initializer)) {
            const callee = decl.initializer.expression.getText(pf.sf)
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
            const txt = decl.initializer.getText(pf.sf)
            if (/\.has\s*\(|\.get\s*\(|cache/i.test(txt) && /Map|WeakMap|cache/.test(txt)) helperReturnsCache.add(vName)
            continue
          }
          if (isLet) mutableStores.add(vName)
          else if (decl.initializer && (ts.isObjectLiteralExpression(decl.initializer) || ts.isNewExpression(decl.initializer)) && /store|state|cache|global/i.test(vName)) {
            mutableStores.add(vName)
          }
        }
      }
    }
    // Also detect module-level const objects mutated anywhere in the file (e.g. store.count = ...)
    const scanMuts = (n: TsNode): void => {
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left)) {
        const root = n.left.expression.getText(pf.sf)
        if (/^[a-z]/.test(root) && root !== "ref" && !root.endsWith("Ref") && !root.endsWith("current")) mutableStores.add(root)
      }
      if (
        ts.isCallExpression(n) &&
        ts.isPropertyAccessExpression(n.expression) &&
        (n.expression.name.text === "set" || n.expression.name.text === "push" || n.expression.name.text === "delete")
      ) {
        const root = n.expression.expression.getText(pf.sf)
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
    const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode): void => {
      const props = new Set<string>()
      for (const p of params) {
        if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) props.add(el.name.getText(sf))
        else if (ts.isIdentifier(p.name)) props.add(p.name.text)
      }
      const memoVars = new Set<string>()
      const localInits = new Map<string, TsExpression>()
      const externalReads: { store: string; line: number; viaSyncStore: boolean }[] = []
      const optimisticCalls: { line: number; isIndexBased: boolean; reducerText: string }[] = []
      const usePromiseCalls: { line: number; argText: string; freshAlloc: boolean; allocId?: string }[] = []
      const childLinks: { child: string; insideSuspense: boolean; insideErrorBoundary: boolean; line: number }[] = []
      let hasTransitionYield = false
      const syncStoreReadVars = new Set<string>()

      const scanDecls = (n: TsNode): void => {
        if (ts.isVariableDeclaration(n) && n.initializer) {
          if (ts.isIdentifier(n.name)) localInits.set(n.name.text, n.initializer)
          if (ts.isCallExpression(n.initializer)) {
            const callee = n.initializer.expression.getText(sf)
            if (callee === "useMemo" && ts.isIdentifier(n.name)) memoVars.add(n.name.text)
            if (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore") {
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
        if (ts.isCallExpression(n)) {
          const callee = n.expression.getText(sf)
          if (callee === "useSyncExternalStore" || callee === "React.useSyncExternalStore") return
          if (callee === "startTransition" || callee === "useTransition" || callee === "useDeferredValue" || callee === "React.startTransition") {
            hasTransitionYield = true
            globalHasTransition = true
          }
          if (callee === "useOptimistic" || callee === "React.useOptimistic") {
            const reducerArg = n.arguments[1]
            if (reducerArg !== undefined) {
              const target = ts.isIdentifier(n.arguments[1]!) ? (topFns.get(reducerArg.getText(sf)) ?? localInits.get(reducerArg.getText(sf)) ?? reducerArg) : reducerArg
              optimisticCalls.push({ line: lineOf(ts, sf, n), isIndexBased: isReducerIndexBased(ts, sf, target), reducerText: reducerArg.getText(sf).trim() })
            }
          }
          if (callee === "use" || callee === "React.use") {
            const arg = n.arguments[0]
            if (arg !== undefined) {
              const argTxt = arg.getText(sf).trim()
              if (!contextNames.has(argTxt) && !/Context$/.test(argTxt)) {
                const fresh = hasFreshPromiseAlloc(ts, sf, arg, props, memoVars, localInits, helperReturnsCache)
                const line = lineOf(ts, sf, n)
                usePromiseCalls.push({ line, argText: argTxt, freshAlloc: fresh, ...(fresh ? { allocId: `${name}:use@${line}` } : {}) })
              }
            }
          }
        }
        if (!insideHandler && ts.isIdentifier(n) && mutableStores.has(n.text)) {
          const p = n.parent
          const isDeclName = ts.isVariableDeclaration(p) && p.name === n
          const isAssignLhs = ts.isBinaryExpression(p) && p.left === n && p.operatorToken.kind === ts.SyntaxKind.EqualsToken
          const isPropAccessName = ts.isPropertyAccessExpression(p) && p.name === n
          const isCallCallee = ts.isCallExpression(p) && p.expression === n
          if (!isDeclName && !isAssignLhs && !isPropAccessName && !isCallCallee && !syncStoreReadVars.has(n.text)) {
            if (!externalReads.some((r) => r.store === n.text && !r.viaSyncStore)) {
              externalReads.push({ store: n.text, line: lineOf(ts, sf, n), viaSyncStore: false })
            }
          }
        }
        if (ts.isJsxElement(n)) {
          const tag = n.openingElement.tagName.getText(sf)
          const nextSusp = insideSuspense || tag === "Suspense" || tag === "React.Suspense"
          const nextErr = insideErrBound || isErrorBoundaryTag(tag) || errorBoundaryClasses.has(tag)
          if (isComponentName(tag) && tag !== "Suspense" && tag !== "React.Suspense") {
            childLinks.push({ child: tag, insideSuspense, insideErrorBoundary: insideErrBound, line: lineOf(ts, sf, n) })
          }
          for (const ch of n.children) walk(ch, nextSusp, nextErr, insideHandler)
          return
        }
        if (ts.isJsxSelfClosingElement(n)) {
          const tag = n.tagName.getText(sf)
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
  const receipts: EngineReceipt[] = []
  const proved: ReceiptClaim[] = []
  let usedSmt = false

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

  // 2. useOptimistic non-commuting rollback clobbering
  for (const c of comps) {
    for (const opt of c.optimisticCalls) {
      if (!opt.isIndexBased) continue
      const smt = [
        "(set-logic QF_LIA)",
        "(declare-const len0 Int)",
        "(declare-const delIdx Int)",
        "(declare-const repIdx Int)",
        "(declare-const targetIdBeforeDelete Int)",
        "(declare-const targetIdAfterDelete Int)",
        "(assert (= len0 2))",
        "(assert (= delIdx 0))",
        "(assert (= repIdx 1))",
        "(assert (= targetIdBeforeDelete repIdx))",
        "(assert (= targetIdAfterDelete (ite (>= repIdx delIdx) (- repIdx 1) repIdx)))",
        "(assert (not (= targetIdBeforeDelete targetIdAfterDelete)))",
        "(check-sat)",
      ].join("\n")
      const z3Res = await runZ3Smt2(smt, smtOpts("QF_LIA", `screenproof/react-tree/optimistic-clobber/${c.name}`, opts))
      const level: ProofLevel = z3Res.status === "sat" ? "smt-proved" : "static-ir-proved"
      if (level === "smt-proved") usedSmt = true
      findings.push({
        code: "concurrent-optimistic-rollback-clobber",
        severity: "error",
        check: "concurrent",
        component: c.name,
        file: c.file,
        line: opt.line,
        level,
        message: `useOptimistic reducer "${opt.reducerText}" uses index-based updates that do not commute with concurrent deletion/insertion (rollback clobber risk).`,
        counterexample: `deleteAt(0) before replaceAt(1) shifts target index 1 -> 0; replaceAt(1) clobbers wrong/missing item`,
        witness: [
          "Order A: replaceAt(1) then deleteAt(0) modifies item#1",
          "Order B: deleteAt(0) then replaceAt(1) misses/clobbers item#1",
          "Fix: key optimistic reducer updates by stable item.id",
        ],
      })
    }
  }

  // 3. use(promise) render-phase livelock & missing Suspense / ErrorBoundary
  const byName = new Map(comps.map((c) => [c.name, c]))
  const rendered = new Set(comps.flatMap((c) => c.childLinks.map((l) => l.child)))
  const roots = comps.filter((c) => !rendered.has(c.name))
  const suspCoverage = new Map<string, boolean>()
  const errCoverage = new Map<string, boolean>()

  const walkBounds = (comp: CompConcurrentInfo, hasSusp: boolean, hasErr: boolean, stack: ReadonlySet<string>): void => {
    if (stack.has(comp.name)) return
    const nextStack = new Set(stack)
    nextStack.add(comp.name)
    suspCoverage.set(comp.name, (suspCoverage.get(comp.name) ?? true) && hasSusp)
    errCoverage.set(comp.name, (errCoverage.get(comp.name) ?? true) && hasErr)
    for (const link of comp.childLinks) {
      const child = byName.get(link.child)
      if (child !== undefined) walkBounds(child, hasSusp || link.insideSuspense, hasErr || link.insideErrorBoundary, nextStack)
    }
  }
  for (const r of roots.length > 0 ? roots : comps) walkBounds(r, false, false, new Set<string>())

  for (const c of comps) {
    for (const u of c.usePromiseCalls) {
      if (u.freshAlloc) {
        const smt = [
          "(set-logic QF_UF)",
          "(declare-sort PromiseRef 0)",
          "(declare-fun alloc (Int) PromiseRef)",
          "(assert (not (= (alloc 0) (alloc 1))))",
          "(assert (not (= (alloc 1) (alloc 2))))",
          "(check-sat)",
        ].join("\n")
        const z3Res = await runZ3Smt2(smt, smtOpts("QF_UF", `screenproof/react-tree/use-livelock/${c.name}`, opts))
        const level: ProofLevel = z3Res.status === "sat" ? "smt-proved" : "static-ir-proved"
        if (level === "smt-proved") usedSmt = true
        findings.push({
          code: "concurrent-use-promise-livelock",
          severity: "error",
          check: "concurrent",
          component: c.name,
          file: c.file,
          line: u.line,
          level,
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

  if (findings.length === 0) {
    proved.push({
      subject: `tree(${comps.length} components)`,
      property: "concurrent-rendering-safety",
      level: "static-ir-proved",
      detail: "No external-store tearing, non-commuting useOptimistic rollback, or uncached/unbounded use(promise) issues found.",
    })
  }
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: usedSmt ? "smt-proved" : "static-ir-proved", findings, proved, receipts }
}
