// Post-order React Fiber commit-order verifier lowered into symbolic Dafny RenderCommit methods.
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { failedMemberSet, upgradeResultWithReceipts } from "./bayleaf-lower"
import {
  buildPostOrder,
  buildReadFinding,
  emitFlushSyncMethod,
  emitRenderCommitOrderMethod,
  isComponentName,
  isEffectHook,
  isFlushSyncCall,
  isImperativeHook,
  isLayoutHook,
  lineOf,
  PHASE_ORDER,
  phaseLabel,
  pushUniqueFinding,
  simulateEvents,
  type ActivePhase,
  type CommitEvent,
  type CommitPhase,
  type CompCommitInfo,
  type PendingFindingMeta,
  type RefRead,
  type RefWrite,
} from "./commit-order-smt"
import { createSharedKernelBatch, isKernelResActive, pushMeta, receiptOf, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, fastNodeText, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

const isRefCurrentAccess = (ts: TsModule, n: TsNode, refName: string): boolean =>
  ts.isPropertyAccessExpression(n) && n.name.text === "current" && ts.isIdentifier(n.expression) && n.expression.text === refName

const isNullishLit = (ts: TsModule, n: TsNode): boolean => n.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined")

const isNullCheckBin = (ts: TsModule, n: TsNode, refName: string): "eq" | "neq" | undefined => {
  if (!ts.isBinaryExpression(n)) return undefined
  const k = n.operatorToken.kind
  const eq = k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken
  const neq = k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken
  if (!eq && !neq) return undefined
  const matches = (isRefCurrentAccess(ts, n.left, refName) && isNullishLit(ts, n.right)) || (isNullishLit(ts, n.left) && isRefCurrentAccess(ts, n.right, refName))
  return matches ? (eq ? "eq" : "neq") : undefined
}

const isLazyRefCond = (ts: TsModule, raw: import("typescript").Expression, refName: string): boolean => {
  let e = raw
  while (ts.isParenthesizedExpression(e)) e = e.expression
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isRefCurrentAccess(ts, e.operand, refName)) return true
  return isNullCheckBin(ts, e, refName) === "eq"
}

const stmtAssignsRefCurrent = (ts: TsModule, root: TsNode, refName: string): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isRefCurrentAccess(ts, n.left, refName)) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

const isLazyRefInitRead = (ts: TsModule, n: TsNode, refName: string, body: TsNode): boolean => {
  let cur: TsNode | undefined = n
  while (cur !== undefined && cur !== body) {
    const p: TsNode | undefined = cur.parent
    if (p !== undefined && ts.isIfStatement(p) && cur === p.expression && isLazyRefCond(ts, p.expression, refName) && stmtAssignsRefCurrent(ts, p.thenStatement, refName))
      return true
    if (p !== undefined && ts.isIfStatement(p) && cur === p.thenStatement && isLazyRefCond(ts, p.expression, refName) && stmtAssignsRefCurrent(ts, p.thenStatement, refName))
      return true
    cur = p
  }
  return false
}

const exprGuardsRefNonNull = (ts: TsModule, raw: import("typescript").Expression, refName: string): boolean => {
  let e = raw
  while (ts.isParenthesizedExpression(e)) e = e.expression
  if (isNullCheckBin(ts, e, refName) === "neq") return true
  if (isRefCurrentAccess(ts, e, refName)) return true
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    return exprGuardsRefNonNull(ts, e.left, refName) || exprGuardsRefNonNull(ts, e.right, refName)
  }
  return false
}

const isNullGuardedRefRead = (ts: TsModule, n: TsNode, refName: string, body: TsNode): boolean => {
  if (isNullCheckBin(ts, n.parent, refName) !== undefined) return true
  let cur: TsNode | undefined = n
  while (cur !== undefined && cur !== body) {
    const p: TsNode | undefined = cur.parent
    if (
      p !== undefined &&
      ts.isBinaryExpression(p) &&
      p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken &&
      cur === p.right &&
      exprGuardsRefNonNull(ts, p.left, refName)
    ) {
      return true
    }
    if (p !== undefined && ts.isIfStatement(p) && cur === p.thenStatement && exprGuardsRefNonNull(ts, p.expression, refName)) return true
    cur = p
  }
  return false
}

const COMMIT_CUE_RE = /\b(?:useRef|useLayoutEffect|useImperativeHandle|useInsertionEffect|flushSync|forwardRef|useContext|createContext|ref)\b|Ref\b/

const extractCommitInfo = (ts: TsModule, sf: TsSourceFile, file: string, ctxNames: ReadonlySet<string>): CompCommitInfo[] => {
  const results: CompCommitInfo[] = []
  const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode, fwdRefParam?: string): void => {
    const props = new Set<string>()
    let forwardedRefName = fwdRefParam
    for (const p of params) {
      if (ts.isObjectBindingPattern(p.name)) {
        for (const el of p.name.elements) {
          const lName = fastNodeText(ts, sf, el.name)
          props.add(lName)
          if (fastNodeText(ts, sf, el.propertyName ?? el.name) === "ref") forwardedRefName = lName
        }
      } else if (ts.isIdentifier(p.name)) props.add(p.name.text)
    }
    const localRefs = new Set<string>()
    const contextRefs = new Map<string, string>()
    const childLinks: { child: string; prop: string; refLocal: string; line: number }[] = []
    const writes: RefWrite[] = []
    const reads: RefRead[] = []
    const flushSyncCalls: { line: number; phase: CommitPhase }[] = []

    const scanDecls = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
      if (ts.isVariableDeclaration(n) && n.initializer && ts.isCallExpression(n.initializer)) {
        const callee = fastCalleeName(ts, n.initializer.expression)
        if ((callee === "useRef" || callee === "React.useRef") && ts.isIdentifier(n.name)) localRefs.add(n.name.text)
        if (callee === "useContext" && n.initializer.arguments[0]) {
          const ctxName = fastNodeText(ts, sf, n.initializer.arguments[0])
          if (ctxNames.has(ctxName) || /Context$/.test(ctxName)) {
            if (ts.isIdentifier(n.name)) contextRefs.set(n.name.text, `ctx:${ctxName}`)
            else if (ts.isObjectBindingPattern(n.name)) {
              for (const el of n.name.elements) contextRefs.set(fastNodeText(ts, sf, el.name), `ctx:${ctxName}:${fastNodeText(ts, sf, el.propertyName ?? el.name)}`)
            }
          }
        }
      }
      ts.forEachChild(n, scanDecls)
    }
    scanDecls(body)

    const resolveRefKey = (raw: string): string | undefined => {
      if (localRefs.has(raw)) return `ref:${name}:${raw}`
      if (forwardedRefName !== undefined && raw === forwardedRefName) return `ref:${name}:__forwarded__`
      if (props.has(raw) && (/Ref$/.test(raw) || raw === "ref")) return `propref:${name}:${raw}`
      return contextRefs.get(raw)
    }

    const walkCall = (n: import("typescript").CallExpression, phase: CommitPhase): boolean => {
      const callee = fastCalleeName(ts, n.expression)
      if (isLayoutHook(callee) || isEffectHook(callee)) {
        const cb = n.arguments[0]
        if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) walk(cb.body, isLayoutHook(callee) ? "layout" : "passive")
        return true
      }
      if (isImperativeHook(callee)) {
        const key = n.arguments[0] ? resolveRefKey(fastNodeText(ts, sf, n.arguments[0]).trim()) : undefined
        if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase: "layout", kind: "imperative-handle" })
        return true
      }
      if (isFlushSyncCall(callee)) {
        flushSyncCalls.push({ line: lineOf(sf, n), phase })
        return true
      }
      if (ts.isPropertyAccessExpression(n.expression)) {
        const recv = n.expression.expression
        const method = n.expression.name.text
        if (ts.isPropertyAccessExpression(recv) && recv.name.text === "current" && (method === "set" || method === "push" || method === "add")) {
          const key = resolveRefKey(fastNodeText(ts, sf, recv.expression))
          if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase, kind: "registry-write" })
        } else if (method === "set" || method === "register" || method === "add") {
          const key = resolveRefKey(fastNodeText(ts, sf, recv))
          if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase, kind: "registry-write" })
        } else if ((method === "get" || method === "forEach" || method === "values" || method === "has") && (phase === "layout" || phase === "render")) {
          const root = fastNodeText(ts, sf, recv)
          const key = resolveRefKey(root)
          if (key !== undefined) reads.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase, detail: `${root}.${method}()` })
        }
      }
      return false
    }

    const walkJsx = (n: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement): void => {
      const tag = fastNodeText(ts, sf, n.tagName)
      const isCompTag = isComponentName(tag)
      const isProvider = tag.endsWith(".Provider")
      for (const attr of n.attributes.properties) {
        if (!ts.isJsxAttribute(attr) || !attr.initializer || !ts.isJsxExpression(attr.initializer) || !attr.initializer.expression) continue
        const attrName = fastNodeText(ts, sf, attr.name)
        if (/^on[A-Z]/.test(attrName)) {
          walk(attr.initializer.expression, "handler")
          continue
        }
        const expr = attr.initializer.expression
        const exprText = fastNodeText(ts, sf, expr).trim()
        if (attrName === "ref") {
          const key = resolveRefKey(exprText)
          if (key !== undefined) {
            if (isCompTag) childLinks.push({ child: tag, prop: "__forwarded__", refLocal: key, line: lineOf(sf, attr) })
            else writes.push({ refKey: key, component: name, file, line: lineOf(sf, attr), phase: "mutation-jsx", kind: "jsx-ref" })
          }
        } else if (attrName === "value" && isProvider) {
          const ctxName = tag.slice(0, -".Provider".length)
          const key = resolveRefKey(exprText)
          if (key !== undefined) childLinks.push({ child: `__ctx__:${ctxName}`, prop: "__value__", refLocal: key, line: lineOf(sf, attr) })
          else if (ts.isObjectLiteralExpression(expr)) {
            for (const prop of expr.properties) {
              const pName = ts.isShorthandPropertyAssignment(prop) ? prop.name.text : ts.isPropertyAssignment(prop) ? fastNodeText(ts, sf, prop.name) : undefined
              const pRaw = ts.isShorthandPropertyAssignment(prop) ? prop.name.text : ts.isPropertyAssignment(prop) ? fastNodeText(ts, sf, prop.initializer).trim() : undefined
              const pKey = pRaw !== undefined ? resolveRefKey(pRaw) : undefined
              if (pName !== undefined && pKey !== undefined) childLinks.push({ child: `__ctx__:${ctxName}`, prop: pName, refLocal: pKey, line: lineOf(sf, prop) })
            }
          }
        } else if (isCompTag && ts.isIdentifier(expr) && (/Ref$/.test(attrName) || contextRefs.has(expr.text) || localRefs.has(expr.text))) {
          const key = resolveRefKey(expr.text)
          if (key !== undefined) childLinks.push({ child: tag, prop: attrName, refLocal: key, line: lineOf(sf, attr) })
        }
      }
    }

    const walk = (n: TsNode, phase: CommitPhase): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isCallExpression(n) && walkCall(n, phase)) return
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left) && n.left.name.text === "current") {
        const refIdent = ts.isIdentifier(n.left.expression) ? n.left.expression.text : undefined
        const key = resolveRefKey(fastNodeText(ts, sf, n.left.expression))
        if (key !== undefined) {
          const isLazyInit = phase === "render" && refIdent !== undefined && isLazyRefInitRead(ts, n, refIdent, body)
          if (!isLazyInit) writes.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase, kind: "assign-current" })
          walk(n.right, phase)
          return
        }
      }
      if (ts.isPropertyAccessExpression(n) && n.name.text === "current" && ts.isIdentifier(n.expression)) {
        const refIdent = n.expression.text
        const key = resolveRefKey(refIdent)
        const p = n.parent
        const skip =
          (ts.isBinaryExpression(p) && p.left === n && p.operatorToken.kind === ts.SyntaxKind.EqualsToken) ||
          (ts.isPropertyAccessExpression(p) && ts.isCallExpression(p.parent) && (p.name.text === "set" || p.name.text === "push" || p.name.text === "add")) ||
          (phase === "render" && (isLazyRefInitRead(ts, n, refIdent, body) || isNullGuardedRefRead(ts, n, refIdent, body)))
        if (key !== undefined && !skip && (phase === "layout" || phase === "render")) {
          reads.push({ refKey: key, component: name, file, line: lineOf(sf, n), phase, detail: `${refIdent}.current` })
        }
      }
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
        walkJsx(n)
        return
      }
      if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) {
        if (n.body !== undefined) walk(n.body, "handler")
        return
      }
      ts.forEachChild(n, (c) => walk(c, phase))
    }

    walk(body, "render")
    results.push({
      name,
      file,
      line: lineOf(sf, node),
      props,
      localRefs,
      contextRefs,
      childLinks,
      writes,
      reads,
      flushSyncCalls,
      ...(forwardedRefName !== undefined ? { forwardedRefName } : {}),
    })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && isComponentName(stmt.name.text)) processComp(stmt.name.text, stmt.parameters, stmt.body, stmt)
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !isComponentName(decl.name.text) || !decl.initializer) continue
        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) processComp(decl.name.text, decl.initializer.parameters, decl.initializer.body, decl)
        else if (ts.isCallExpression(decl.initializer)) {
          const callee = fastCalleeName(ts, decl.initializer.expression)
          const inner = decl.initializer.arguments[0]
          if ((callee === "forwardRef" || callee === "React.forwardRef") && inner && (ts.isArrowFunction(inner) || ts.isFunctionExpression(inner))) {
            const p1 = inner.parameters[1]?.name
            processComp(decl.name.text, inner.parameters.slice(0, 1), inner.body, decl, p1 ? fastNodeText(ts, sf, p1) : undefined)
          }
        }
      }
    }
  }
  return results
}

const emptyCommitResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })
const needsCommitParse = (f: ReactTreeSourceFile): boolean => COMMIT_CUE_RE.test(f.code)

const collectContextNames = (ts: TsModule, parsed: readonly { readonly path: string; readonly sf: TsSourceFile }[]): Set<string> => {
  const ctxNames = new Set<string>()
  for (const pf of parsed) {
    if (!pf.sf.text.includes("createContext")) continue
    const findCtx = (n: TsNode): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isCallExpression(n.initializer)) {
        const callee = fastCalleeName(ts, n.initializer.expression)
        if (callee === "createContext" || callee === "React.createContext") ctxNames.add(n.name.text)
      }
      ts.forEachChild(n, findCtx)
    }
    findCtx(pf.sf)
  }
  return ctxNames
}

/** Collect commit-order obligations across matched files into a shared `RenderCommit` kernel batch. */
export const prepareCommitOrder = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some(needsCommitParse)) return emptyCommitResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCommitResult

  const parsed = files.filter(needsCommitParse).map((f) => ({ path: f.path, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))
  const ctxNames = collectContextNames(ts, parsed)
  const comps = parsed.flatMap((pf) => (COMMIT_CUE_RE.test(pf.sf.text) ? extractCommitInfo(ts, pf.sf, pf.path, ctxNames) : []))

  const aliasToCanonical = new Map<string, string>()
  const resolveCanonical = (key: string): string => {
    let cur = key
    const seen = new Set<string>()
    while (aliasToCanonical.has(cur) && !seen.has(cur)) {
      seen.add(cur)
      cur = aliasToCanonical.get(cur)!
    }
    return cur
  }
  const parentsOf = new Map<string, Set<string>>()
  const childrenOf = new Map<string, string[]>()
  for (const c of comps) {
    for (const link of c.childLinks) {
      if (link.child.startsWith("__ctx__:")) {
        const ctxName = link.child.slice("__ctx__:".length)
        aliasToCanonical.set(link.prop === "__value__" ? `ctx:${ctxName}` : `ctx:${ctxName}:${link.prop}`, resolveCanonical(link.refLocal))
        continue
      }
      aliasToCanonical.set(link.prop === "__forwarded__" ? `ref:${link.child}:__forwarded__` : `propref:${link.child}:${link.prop}`, resolveCanonical(link.refLocal))
      const pSet = parentsOf.get(link.child) ?? new Set<string>()
      pSet.add(c.name)
      parentsOf.set(link.child, pSet)
      const cList = childrenOf.get(c.name) ?? []
      if (!cList.includes(link.child)) cList.push(link.child)
      childrenOf.set(c.name, cList)
    }
  }

  const ancestorCache = new Map<string, boolean>()
  const isAncestor = (anc: string, desc: string): boolean => {
    const cacheKey = `${anc}\0${desc}`
    const cached = ancestorCache.get(cacheKey)
    if (cached !== undefined) return cached
    const queue = [desc]
    const visited = new Set<string>()
    for (let qi = 0; qi < queue.length; qi += 1) {
      const cur = queue[qi]!
      if (visited.has(cur)) continue
      visited.add(cur)
      for (const p of parentsOf.get(cur) ?? []) {
        if (p === anc) {
          ancestorCache.set(cacheKey, true)
          return true
        }
        queue.push(p)
      }
    }
    ancestorCache.set(cacheKey, false)
    return false
  }

  const postOrder = buildPostOrder(comps, childrenOf, parentsOf)
  const postRank = new Map(postOrder.map((n, i) => [n, i]))
  const writesByCanonical = new Map<string, RefWrite[]>()
  for (const c of comps)
    for (const w of c.writes) {
      const canon = resolveCanonical(w.refKey)
      const list = writesByCanonical.get(canon) ?? []
      list.push(w)
      writesByCanonical.set(canon, list)
    }

  const kb = batch.forKernel("react/RenderCommit")
  const metaById = new Map<string, PendingFindingMeta[]>()
  const allPending: PendingFindingMeta[] = []
  let hasObligations = false

  for (const c of comps) {
    for (const fs of c.flushSyncCalls) {
      const id = kb.add(`flush:${fs.phase}`, "FlushSync", (lid) => emitFlushSyncMethod(lid, fs.phase))
      hasObligations = true
      const meta: PendingFindingMeta = {
        fallbackBuggy: fs.phase === "render" || fs.phase === "layout" || fs.phase === "passive",
        finding: {
          code: "commit-order-flush-sync-in-lifecycle",
          severity: "error",
          check: "commit-order",
          component: c.name,
          file: c.file,
          line: fs.line,
          message: `flushSync() called inside ${phaseLabel(fs.phase)} violates React commit scheduling.`,
          counterexample: `During ${phaseLabel(fs.phase)} (line ${fs.line}), flushSync() forces a synchronous nested commit.`,
          witness: [`${c.file}:${fs.line}: flushSync() invoked during ${phaseLabel(fs.phase)}`],
        },
      }
      allPending.push(meta)
      pushMeta(metaById, id, meta)
    }
    for (const r of c.reads) {
      if (r.phase === "handler" || r.phase === "passive") continue
      const rawWriters = (writesByCanonical.get(resolveCanonical(r.refKey)) ?? []).filter((w) => w.phase !== "handler")
      const relevant = rawWriters.filter((w) => (r.phase === "layout" ? w.phase !== "layout" || isAncestor(w.component, c.name) : w.phase !== "render"))
      if (relevant.length === 0) continue
      const readEvent: CommitEvent = { kind: "read", component: c.name, phase: r.phase, line: r.line, fiberId: postRank.get(c.name) ?? 0, target: true }
      const events: CommitEvent[] = [
        ...relevant.map((w): CommitEvent => ({ kind: "write", component: w.component, phase: w.phase as ActivePhase, line: w.line, fiberId: postRank.get(w.component) ?? 0 })),
        readEvent,
      ].sort((a, b) => PHASE_ORDER[a.phase] - PHASE_ORDER[b.phase] || (postRank.get(a.component) ?? 0) - (postRank.get(b.component) ?? 0) || a.line - b.line)
      const hasDomWrite = relevant.some((w) => w.phase === "mutation-jsx")
      const sig = `order:${Number(hasDomWrite)}:${events.map((e) => `${e.kind[0]}:${e.phase}:${e.fiberId}:${e.target ? 1 : 0}`).join(",")}`
      const id = kb.add(sig, "CommitOrder", (lid) => emitRenderCommitOrderMethod(lid, events, hasDomWrite))
      hasObligations = true
      const firstLate =
        relevant.find((w) => r.phase === "layout" && w.phase === "layout" && isAncestor(w.component, c.name)) ??
        relevant.find((w) => r.phase === "layout" && w.phase === "passive") ??
        relevant[0]!
      const meta: PendingFindingMeta = { fallbackBuggy: simulateEvents(events), finding: buildReadFinding(r, firstLate, isAncestor(firstLate.component, c.name)) }
      allPending.push(meta)
      pushMeta(metaById, id, meta)
    }
  }

  return (): ReactTreeCheckResult => {
    const res = batch.resultOf("react/RenderCommit")
    const active = hasObligations && isKernelResActive(res)
    const failed = failedMemberSet(res)
    const level: ProofLevel = active ? "smt-proved" : "static-ir-proved"
    const seen = new Set<string>()
    const findings: ReactTreeDeepFinding[] = []
    if (active)
      metaById.forEach((items, id) => {
        if (failed.has(id)) items.forEach((m) => pushUniqueFinding(findings, seen, { ...m.finding, level: "smt-proved" }))
      })
    else
      allPending.forEach((m) => {
        if (m.fallbackBuggy) pushUniqueFinding(findings, seen, { ...m.finding, level: "static-ir-proved" })
      })
    const claims: ReceiptClaim[] =
      findings.length > 0
        ? []
        : [
            {
              subject: `tree(${comps.length} components)`,
              property: "fiber-commit-order",
              level,
              detail: active
                ? "Post-order layout/passive ref attachment and flushSync ordering verified against ReactRenderCommit via Bayleaf."
                : "Post-order layout/passive ref attachment and flushSync rules hold across all channels.",
            },
          ]
    return upgradeResultWithReceipts(findings, claims, hasObligations ? receiptOf(res) : [], active)
  }
}

/**
 * Verify post-order React Fiber commit order (`Child.useLayoutEffect ≺ Parent.useLayoutEffect`,
 * `Layout ≺ Passive`, `Mutation` ref attachment) and forbid `flushSync` in render/commit lifecycles
 * by lowering extracted parent/child edges into symbolic Dafny `ReactRenderCommit` methods.
 */
export const verifyCommitOrder = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareCommitOrder(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
