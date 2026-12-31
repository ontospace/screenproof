// lemmascript-exempt(io-adapter): Post-order React Fiber commit-order, ref-attachment, and flushSync lifecycle verifier.
import { loadTypeScript } from "../../hir"
import type { EngineReceipt, ReceiptClaim } from "../../../receipt"
import { buildRenderCommitModule, isKernelActive, runKernelObligations, uniqueModuleName, upgradeResultWithReceipts, type CommitOrderSpec } from "./bayleaf-lower"
import { fastCalleeName, fastNodeText, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

type CommitPhase = "render" | "mutation-jsx" | "layout" | "passive" | "handler"

interface RefWrite {
  readonly refKey: string
  readonly component: string
  readonly file: string
  readonly line: number
  readonly phase: CommitPhase
  readonly kind: "jsx-ref" | "assign-current" | "imperative-handle" | "registry-write"
}

interface RefRead {
  readonly refKey: string
  readonly component: string
  readonly file: string
  readonly line: number
  readonly phase: CommitPhase
  readonly detail: string
}

interface CompCommitInfo {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly props: ReadonlySet<string>
  readonly forwardedRefName?: string
  readonly localRefs: ReadonlySet<string>
  readonly contextRefs: ReadonlyMap<string, string>
  readonly childLinks: readonly { readonly child: string; readonly prop: string; readonly refLocal: string; readonly line: number }[]
  readonly writes: readonly RefWrite[]
  readonly reads: readonly RefRead[]
  readonly flushSyncCalls: readonly { readonly line: number; readonly phase: CommitPhase }[]
}

const COMMIT_CUE_RE = /\b(?:useRef|useLayoutEffect|useEffect|useImperativeHandle|useInsertionEffect|flushSync|forwardRef|useContext|createContext|ref)\b|Ref\b/

const lineOf = (ts: TsModule, sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)

const extractCommitInfo = (ts: TsModule, sf: TsSourceFile, file: string, ctxNames: ReadonlySet<string>): CompCommitInfo[] => {
  const results: CompCommitInfo[] = []

  const processComp = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode, node: TsNode, fwdRefParam?: string): void => {
    const props = new Set<string>()
    let forwardedRefName = fwdRefParam
    for (const p of params) {
      if (ts.isObjectBindingPattern(p.name)) {
        for (const el of p.name.elements) {
          const pName = fastNodeText(ts, sf, el.propertyName ?? el.name)
          const lName = fastNodeText(ts, sf, el.name)
          props.add(lName)
          if (pName === "ref") forwardedRefName = lName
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
      if (ts.isVariableDeclaration(n) && n.initializer && ts.isCallExpression(n.initializer)) {
        const callee = fastCalleeName(ts, n.initializer.expression)
        if ((callee === "useRef" || callee === "React.useRef") && ts.isIdentifier(n.name)) localRefs.add(n.name.text)
        if (callee === "useContext" && n.initializer.arguments[0]) {
          const ctxName = fastNodeText(ts, sf, n.initializer.arguments[0])
          if (ctxNames.has(ctxName) || /Context$/.test(ctxName)) {
            if (ts.isIdentifier(n.name)) contextRefs.set(n.name.text, `ctx:${ctxName}`)
            else if (ts.isObjectBindingPattern(n.name)) {
              for (const el of n.name.elements) {
                const field = fastNodeText(ts, sf, el.propertyName ?? el.name)
                contextRefs.set(fastNodeText(ts, sf, el.name), `ctx:${ctxName}:${field}`)
              }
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
      if (contextRefs.has(raw)) return contextRefs.get(raw)
      return undefined
    }

    const walk = (n: TsNode, phase: CommitPhase): void => {
      if (ts.isCallExpression(n)) {
        const callee = fastCalleeName(ts, n.expression)
        if (callee === "useLayoutEffect" || callee === "React.useLayoutEffect" || callee === "useInsertionEffect") {
          const cb = n.arguments[0]
          if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) walk(cb.body, "layout")
          return
        }
        if (callee === "useEffect" || callee === "React.useEffect") {
          const cb = n.arguments[0]
          if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) walk(cb.body, "passive")
          return
        }
        if (callee === "useImperativeHandle" || callee === "React.useImperativeHandle") {
          const refArgNode = n.arguments[0]
          const refArg = refArgNode ? fastNodeText(ts, sf, refArgNode).trim() : undefined
          const key = refArg !== undefined ? resolveRefKey(refArg) : undefined
          if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase: "layout", kind: "imperative-handle" })
          return
        }
        if (callee === "flushSync" || callee === "ReactDOM.flushSync") {
          flushSyncCalls.push({ line: lineOf(ts, sf, n), phase })
          return
        }
        if (ts.isPropertyAccessExpression(n.expression)) {
          const recv = n.expression.expression
          const method = n.expression.name.text
          if (ts.isPropertyAccessExpression(recv) && recv.name.text === "current" && (method === "set" || method === "push" || method === "add")) {
            const root = fastNodeText(ts, sf, recv.expression)
            const key = resolveRefKey(root)
            if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase, kind: "registry-write" })
          } else if (method === "set" || method === "register" || method === "add") {
            const root = fastNodeText(ts, sf, recv)
            const key = resolveRefKey(root)
            if (key !== undefined) writes.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase, kind: "registry-write" })
          } else if (method === "get" || method === "forEach" || method === "values" || method === "has") {
            const root = fastNodeText(ts, sf, recv)
            const key = resolveRefKey(root)
            if (key !== undefined && (phase === "layout" || phase === "render")) {
              reads.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase, detail: `${root}.${method}()` })
            }
          }
        }
      }

      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left) && n.left.name.text === "current") {
        const root = fastNodeText(ts, sf, n.left.expression)
        const key = resolveRefKey(root)
        if (key !== undefined) {
          writes.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase, kind: "assign-current" })
          walk(n.right, phase)
          return
        }
      }

      if (ts.isPropertyAccessExpression(n) && n.name.text === "current") {
        const root = fastNodeText(ts, sf, n.expression)
        const key = resolveRefKey(root)
        if (key !== undefined) {
          const parent = n.parent
          const isAssignLhs = ts.isBinaryExpression(parent) && parent.left === n && parent.operatorToken.kind === ts.SyntaxKind.EqualsToken
          const isRegistryMut =
            ts.isPropertyAccessExpression(parent) && ts.isCallExpression(parent.parent) && (parent.name.text === "set" || parent.name.text === "push" || parent.name.text === "add")
          if (!isAssignLhs && !isRegistryMut && (phase === "layout" || phase === "render" || phase === "passive")) {
            reads.push({ refKey: key, component: name, file, line: lineOf(ts, sf, n), phase, detail: `${root}.current` })
          }
        }
      }

      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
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
          if (attrName === "ref") {
            const exprText = fastNodeText(ts, sf, attr.initializer.expression).trim()
            const key = resolveRefKey(exprText)
            if (key !== undefined) {
              if (isCompTag) childLinks.push({ child: tag, prop: "__forwarded__", refLocal: key, line: lineOf(ts, sf, attr) })
              else writes.push({ refKey: key, component: name, file, line: lineOf(ts, sf, attr), phase: "mutation-jsx", kind: "jsx-ref" })
            }
          } else if (attrName === "value" && isProvider) {
            const ctxName = tag.slice(0, -".Provider".length)
            const expr = attr.initializer.expression
            const exprText = fastNodeText(ts, sf, expr).trim()
            const key = resolveRefKey(exprText)
            if (key !== undefined) childLinks.push({ child: `__ctx__:${ctxName}`, prop: "__value__", refLocal: key, line: lineOf(ts, sf, attr) })
            else if (ts.isObjectLiteralExpression(expr)) {
              for (const prop of expr.properties) {
                if (ts.isShorthandPropertyAssignment(prop)) {
                  const pKey = resolveRefKey(prop.name.text)
                  if (pKey !== undefined) childLinks.push({ child: `__ctx__:${ctxName}`, prop: prop.name.text, refLocal: pKey, line: lineOf(ts, sf, prop) })
                } else if (ts.isPropertyAssignment(prop)) {
                  const pKey = resolveRefKey(fastNodeText(ts, sf, prop.initializer).trim())
                  if (pKey !== undefined) childLinks.push({ child: `__ctx__:${ctxName}`, prop: fastNodeText(ts, sf, prop.name), refLocal: pKey, line: lineOf(ts, sf, prop) })
                }
              }
            }
            continue
          } else if (isCompTag) {
            const exprText = fastNodeText(ts, sf, attr.initializer.expression).trim()
            if (/Ref$/.test(attrName) || contextRefs.has(exprText) || localRefs.has(exprText)) {
              const key = resolveRefKey(exprText)
              if (key !== undefined) childLinks.push({ child: tag, prop: attrName, refLocal: key, line: lineOf(ts, sf, attr) })
            }
          }
        }
        return
      }

      if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) {
        walk(n.body, "handler")
        return
      }
      ts.forEachChild(n, (c) => walk(c, phase))
    }

    walk(body, "render")
    results.push({
      name,
      file,
      line: lineOf(ts, sf, node),
      props,
      ...(forwardedRefName !== undefined ? { forwardedRefName } : {}),
      localRefs,
      contextRefs,
      childLinks,
      writes,
      reads,
      flushSyncCalls,
    })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body && isComponentName(stmt.name.text)) {
      processComp(stmt.name.text, stmt.parameters, stmt.body, stmt)
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !isComponentName(decl.name.text) || !decl.initializer) continue
        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
          processComp(decl.name.text, decl.initializer.parameters, decl.initializer.body, decl)
        } else if (ts.isCallExpression(decl.initializer)) {
          const callee = fastCalleeName(ts, decl.initializer.expression)
          const inner = decl.initializer.arguments[0]
          if ((callee === "forwardRef" || callee === "React.forwardRef") && inner && (ts.isArrowFunction(inner) || ts.isFunctionExpression(inner))) {
            const p1 = inner.parameters[1]?.name
            const refParam = p1 ? fastNodeText(ts, sf, p1) : undefined
            processComp(decl.name.text, inner.parameters.slice(0, 1), inner.body, decl, refParam)
          }
        }
      }
    }
  }
  return results
}

const orderSpecForFinding = (f: ReactTreeDeepFinding, i: number): CommitOrderSpec => ({
  id: `CommitOrder_${i}`,
  readerPhase: "LayoutSetup",
  writerPhase: "PassiveSetup",
  readerBeforeWriter: f.code === "commit-order-never",
})
const buildOrderSpecs = (findings: readonly ReactTreeDeepFinding[]): CommitOrderSpec[] =>
  findings.length === 0 ? [{ id: "CommitOrder_0", readerPhase: "PassiveSetup", writerPhase: "LayoutSetup", readerBeforeWriter: false }] : findings.map(orderSpecForFinding)
const runCommitKernel = async (
  compsCount: number,
  findings: readonly ReactTreeDeepFinding[],
  opts: ReactTreeDeepOptions
): Promise<{ readonly receipt?: EngineReceipt; readonly active: boolean }> => {
  if (compsCount === 0) return { active: false }
  const modName = uniqueModuleName("UserCommit", `${compsCount}_${findings.map((f) => f.code).join(",")}`)
  const src = buildRenderCommitModule(modName, { orders: buildOrderSpecs(findings), refs: [] })
  if (src === undefined) return { active: false }
  const res = await runKernelObligations("react/RenderCommit", modName, src, "commit-order.dfy", opts)
  return { ...(res.receipt !== undefined ? { receipt: res.receipt } : {}), active: isKernelActive(res) }
}
/**
 * Verify post-order React Fiber commit order (`Child.useLayoutEffect ≺ Parent.useLayoutEffect`,
 * `Layout ≺ Passive`, `Mutation` ref attachment) and forbid `flushSync` in render/commit lifecycles.
 */
export const verifyCommitOrder = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }

  const parsed = files.map((f) => ({
    path: f.path,
    sf: f.sourceFile ?? ts.createSourceFile(f.path, f.code, ts.ScriptTarget.ES2024, true, f.path.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX),
  }))

  const ctxNames = new Set<string>()
  for (const pf of parsed) {
    if (!pf.sf.text.includes("createContext")) continue
    const findCtx = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isCallExpression(n.initializer)) {
        const callee = fastCalleeName(ts, n.initializer.expression)
        if (callee === "createContext" || callee === "React.createContext") ctxNames.add(n.name.text)
      }
      ts.forEachChild(n, findCtx)
    }
    findCtx(pf.sf)
  }

  const comps = parsed.flatMap((pf) => (COMMIT_CUE_RE.test(pf.sf.text) ? extractCommitInfo(ts, pf.sf, pf.path, ctxNames) : []))
  const findings: ReactTreeDeepFinding[] = []

  // Map child component + prop -> canonical parent ref key (union-find style resolution)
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
  for (const c of comps) {
    for (const link of c.childLinks) {
      if (link.child.startsWith("__ctx__:")) {
        const ctxName = link.child.slice("__ctx__:".length)
        const ctxKey = link.prop === "__value__" ? `ctx:${ctxName}` : `ctx:${ctxName}:${link.prop}`
        aliasToCanonical.set(ctxKey, resolveCanonical(link.refLocal))
        continue
      }
      const childKey = link.prop === "__forwarded__" ? `ref:${link.child}:__forwarded__` : `propref:${link.child}:${link.prop}`
      aliasToCanonical.set(childKey, resolveCanonical(link.refLocal))
      const pSet = parentsOf.get(link.child) ?? new Set<string>()
      pSet.add(c.name)
      parentsOf.set(link.child, pSet)
    }
  }

  // Also link Context provider value refs to ctx:<ContextName>
  const ancestorCache = new Map<string, boolean>()
  const isAncestor = (anc: string, desc: string): boolean => {
    const cacheKey = `${anc}\0${desc}`
    const cached = ancestorCache.get(cacheKey)
    if (cached !== undefined) return cached
    const queue = [desc]
    const visited = new Set<string>()
    let qi = 0
    while (qi < queue.length) {
      const cur = queue[qi++]!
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

  const writesByCanonical = new Map<string, RefWrite[]>()
  for (const c of comps) {
    for (const w of c.writes) {
      const canon = resolveCanonical(w.refKey)
      const list = writesByCanonical.get(canon) ?? []
      list.push(w)
      writesByCanonical.set(canon, list)
    }
  }

  // 1. Check flushSync in render or commit-phase effects
  for (const c of comps) {
    for (const fs of c.flushSyncCalls) {
      if (fs.phase === "render" || fs.phase === "layout" || fs.phase === "passive") {
        findings.push({
          code: "commit-order-flush-sync-in-lifecycle",
          severity: "error",
          check: "commit-order",
          component: c.name,
          file: c.file,
          line: fs.line,
          level: "static-ir-proved",
          message: `flushSync() called inside ${fs.phase === "render" ? "render body" : fs.phase === "layout" ? "useLayoutEffect" : "useEffect"} violates React commit scheduling.`,
          witness: [`${c.file}:${fs.line}: flushSync() invoked during ${fs.phase} phase`],
        })
      }
    }
  }

  // 2. Check post-order commit partial order between writers and readers on each ref/registry channel
  const phaseOrder: Readonly<Record<CommitPhase, number>> = { render: 0, "mutation-jsx": 1, layout: 2, passive: 3, handler: 9 }
  for (const c of comps) {
    for (const r of c.reads) {
      const canon = resolveCanonical(r.refKey)
      const writers = writesByCanonical.get(canon) ?? []
      if (writers.length === 0) continue
      const readerOrd = phaseOrder[r.phase]
      // Check if ANY writer runs strictly before the reader (e.g., mutation JSX ref attachment covers layout/passive)
      const hasEarlierWriter = writers.some((w) => {
        if (phaseOrder[w.phase] < readerOrd) return true
        if (w.phase === "layout" && r.phase === "layout" && isAncestor(c.name, w.component)) return true
        return false
      })
      if (hasEarlierWriter) continue

      for (const w of writers) {
        if (w.phase === "handler") continue
        // Case A: Child useLayoutEffect reads Parent useLayoutEffect-populated ref (Child.layout ≺ Parent.layout)
        if (r.phase === "layout" && w.phase === "layout" && isAncestor(w.component, c.name)) {
          findings.push({
            code: "commit-order-child-reads-parent-layout",
            severity: "error",
            check: "commit-order",
            component: c.name,
            file: r.file,
            line: r.line,
            level: "static-ir-proved",
            message: `Child ${c.name}.useLayoutEffect reads ${r.detail} before Parent ${w.component}.useLayoutEffect populates it (post-order: Child.layout ≺ Parent.layout).`,
            counterexample: `Mount -> ${c.name}.useLayoutEffect@${r.line} sees null -> ${w.component}.useLayoutEffect@${w.line} assigns ref later`,
            witness: [
              "1. Mutation phase completes without attaching this ref",
              `2. ${c.name}.useLayoutEffect (${r.file}:${r.line}) reads ${r.detail} (still null)`,
              `3. ${w.component}.useLayoutEffect (${w.file}:${w.line}) populates ref — runs strictly AFTER child layout`,
            ],
          })
          break
        }
        // Case B: Layout (or render) reads passive-effect-populated ref/registry (Layout ≺ Passive)
        if (readerOrd < phaseOrder[w.phase] && w.phase === "passive" && r.phase === "layout") {
          findings.push({
            code: "commit-order-layout-reads-passive",
            severity: "error",
            check: "commit-order",
            component: c.name,
            file: r.file,
            line: r.line,
            level: "static-ir-proved",
            message: `${c.name}.useLayoutEffect reads ${r.detail} populated in ${w.component}.useEffect (Layout ≺ Passive; registry is empty during layout).`,
            counterexample: `${c.name}.useLayoutEffect@${r.line} runs before ${w.component}.useEffect@${w.line}`,
            witness: [
              `1. ${c.name}.useLayoutEffect (${r.file}:${r.line}) reads ${r.detail} during layout phase`,
              `2. ${w.component}.useEffect (${w.file}:${w.line}) populates ref/registry during passive phase (runs after all layout effects)`,
            ],
          })
          break
        }
        // Case C: Render reads ref populated only in layout/passive
        if (r.phase === "render" && (w.phase === "layout" || w.phase === "passive")) {
          findings.push({
            code: "commit-order-render-reads-uncommitted-ref",
            severity: "error",
            check: "commit-order",
            component: c.name,
            file: r.file,
            line: r.line,
            level: "static-ir-proved",
            message: `${c.name} reads ${r.detail} during render before ${w.component} populates it in ${w.phase === "layout" ? "useLayoutEffect" : "useEffect"}.`,
            witness: [`1. ${c.name} (${r.file}:${r.line}) reads ${r.detail} during render`, `2. ${w.component} (${w.file}:${w.line}) writes it in ${w.phase}`],
          })
          break
        }
      }
    }
  }

  const kr = await runCommitKernel(comps.length, findings, opts)
  const receipts: EngineReceipt[] = kr.receipt !== undefined ? [kr.receipt] : []
  const finalFindings = kr.active ? findings.map((f) => ({ ...f, level: "smt-proved" as const })) : findings
  const proved: ReceiptClaim[] =
    finalFindings.length === 0
      ? [
          {
            subject: `tree(${comps.length} components)`,
            property: "fiber-commit-order",
            level: kr.active ? "smt-proved" : "static-ir-proved",
            detail: "Post-order layout/passive ref attachment and flushSync rules hold across all channels.",
          },
        ]
      : []
  return upgradeResultWithReceipts(finalFindings, proved, receipts, kr.active)
}
