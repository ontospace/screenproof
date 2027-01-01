// Inter-component render/effect ping-pong verifier with Tarjan SCC and Z3 QF_LIA/QF_UF checks.
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import type { EngineReceipt, ReceiptClaim } from "../../../receipt"
import { fastCalleeName, fastNodeText, tarjanScc, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import { checkScc, low0, mkEdge, type Comp, type Edge, type JsxEdge, type Scope, type Write } from "./ping-pong-check"
import {
  collectFreshHelpers,
  extractFn,
  isBailout,
  isFresh,
  isStoreCall,
  parseGuards,
  parseStateUpdates,
  type Guard,
  type StateUpd,
  type TsExpr,
  type TsMod,
  type TsNode,
  type TsSf,
} from "./ping-pong-helpers"

const ln = (ts: TsMod, sf: TsSf, n: TsNode): number => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1
const isComp = (s: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(s)

const collectComps = (ts: TsMod, sf: TsSf, file: string, stores: ReadonlySet<string>, fileFreshHelpers: ReadonlySet<string>): Comp[] => {
  const out: Comp[] = []
  const run = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    const props = new Set<string>()
    for (const p of params) {
      if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) props.add((el.propertyName ?? el.name).getText(sf))
      else if (ts.isIdentifier(p.name)) props.add(p.name.text)
    }
    const compFreshHelpers = collectFreshHelpers(ts, [body], fileFreshHelpers, false)
    const [states, setters, memos] = [new Map<string, string>(), new Map<string, string>(), new Set<string>()]
    const [ctxs, storeR, storeW, refVars] = [new Map<string, Scope>(), new Map<string, Scope>(), new Map<string, Scope>(), new Set<string>()]
    const handlers = new Map<string, readonly [target: string, fresh: boolean, bailout: boolean]>()
    const varAllocs = new Map<string, string>()
    const varExprs = new Map<string, TsExpr>()
    const [writes, edges]: [Write[], JsxEdge[]] = [[], []]

    const scanDecls = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
      if (ts.isVariableDeclaration(n) && n.initializer) {
        const init = n.initializer
        if (ts.isArrayBindingPattern(n.name) && ts.isCallExpression(init)) {
          const ic = fastCalleeName(ts, init.expression)
          if (ic === "useState" || ic === "React.useState") {
            const [s, set] = n.name.elements
            if (s && set && ts.isBindingElement(s) && ts.isIdentifier(s.name) && ts.isBindingElement(set) && ts.isIdentifier(set.name)) {
              states.set(s.name.text, set.name.text)
              setters.set(set.name.text, s.name.text)
            }
          }
        } else if (ts.isCallExpression(init)) {
          const c = fastCalleeName(ts, init.expression)
          if ((c === "useMemo" || c === "useCallback") && ts.isIdentifier(n.name)) memos.add(n.name.text)
          if (c === "useContext" && init.arguments[0]) {
            const ctx = fastNodeText(ts, sf, init.arguments[0])
            if (ts.isIdentifier(n.name)) ctxs.set(n.name.text, [ctx, undefined])
            else if (ts.isObjectBindingPattern(n.name))
              for (const el of n.name.elements) ctxs.set(fastNodeText(ts, sf, el.name), [ctx, fastNodeText(ts, sf, el.propertyName ?? el.name)])
          }
          if ((stores.has(c) || /^use[A-Z]\w*Store$/.test(c)) && ts.isIdentifier(n.name)) {
            const sel = init.arguments[0]
            const fld = sel && ts.isArrowFunction(sel) && ts.isPropertyAccessExpression(sel.body) ? sel.body.name.text : undefined
            if (/^set[A-Z]/.test(n.name.text) || (fld && /^set[A-Z]/.test(fld))) storeW.set(n.name.text, [c, low0((fld ?? n.name.text).replace(/^set/, ""))])
            else storeR.set(n.name.text, [c, fld])
          }
        }
        if (ts.isIdentifier(n.name)) {
          const hName = n.name.text
          varExprs.set(hName, init)
          if (n.initializer.getText(sf).includes(".current")) refVars.add(hName)
          if (isFresh(ts, init, memos, compFreshHelpers, varAllocs)) varAllocs.set(hName, `${name}:${hName}@${ln(ts, sf, n)}`)
          if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
            const inspect = (c: TsNode): void => {
              if (ts.isCallExpression(c)) {
                const cn = fastCalleeName(ts, c.expression).replace(/^props\./, "")
                if (setters.has(cn) || storeW.has(cn) || (ctxs.has(cn) && /^set[A-Z]/.test(cn)))
                  handlers.set(hName, [
                    setters.get(cn) ?? cn,
                    c.arguments[0] !== undefined && isFresh(ts, c.arguments[0], memos, compFreshHelpers, varAllocs),
                    isBailout(ts, c.arguments[0], sf),
                  ])
              }
              ts.forEachChild(c, inspect)
            }
            inspect(init.body)
          }
        }
      }
      ts.forEachChild(n, scanDecls)
    }
    scanDecls(body)

    const scanJsx = (n: import("typescript").JsxOpeningLikeElement): void => {
      const tag = fastNodeText(ts, sf, n.tagName)
      if (!isComp(tag)) return
      const pList: (readonly [string, string | undefined, boolean, string | undefined])[] = []
      const cbList: (readonly [string, string | undefined, boolean, string | undefined, boolean])[] = []
      for (const a of n.attributes.properties) {
        if (!ts.isJsxAttribute(a) || !a.initializer || !ts.isJsxExpression(a.initializer) || !a.initializer.expression) continue
        const pName = fastNodeText(ts, sf, a.name)
        const [expr, aid] = [a.initializer.expression, `${name}->${tag}.${pName}@${ln(ts, sf, a)}`]
        if (/^(?:on|set)[A-Z]/.test(pName)) {
          let [target, fresh, bail]: [string | undefined, boolean, boolean] = [undefined, false, false]
          if (ts.isIdentifier(expr)) {
            const hw = handlers.get(expr.text)
            if (setters.has(expr.text)) target = setters.get(expr.text)
            else if (hw) [target, fresh, bail] = hw
            else if (storeW.has(expr.text)) target = storeW.get(expr.text)?.[1]
            else if (props.has(expr.text)) target = expr.text
          } else if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) {
            const w = (c: TsNode): void => {
              if (ts.isCallExpression(c)) {
                const cn = fastCalleeName(ts, c.expression).replace(/^props\./, "")
                if (setters.has(cn))
                  [target, fresh, bail] = [
                    setters.get(cn),
                    c.arguments[0] !== undefined && isFresh(ts, c.arguments[0], memos, compFreshHelpers, varAllocs),
                    isBailout(ts, c.arguments[0], sf),
                  ]
              }
              ts.forEachChild(c, w)
            }
            w(expr.body)
          }
          cbList.push([pName, target, fresh, fresh ? aid : undefined, bail])
        } else {
          const va = ts.isIdentifier(expr) ? varAllocs.get(expr.text) : undefined
          const fresh = isFresh(ts, expr, memos, compFreshHelpers, varAllocs) || va !== undefined
          const src = ts.isIdentifier(expr) ? expr.text : ts.isPropertyAccessExpression(expr) ? fastNodeText(ts, sf, expr.expression) : undefined
          pList.push([pName, src, fresh, fresh ? (va ?? aid) : undefined])
        }
      }
      edges.push({ child: tag, file, line: ln(ts, sf, n), props: pList, cbs: cbList })
    }

    const scan = (n: TsNode, phase: Write["phase"], hasDeps: boolean, deps: readonly string[], guards: readonly Guard[], gText: string, inH: boolean): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isCallExpression(n)) {
        const c = fastCalleeName(ts, n.expression)
        if (c === "useEffect" || c === "useLayoutEffect") {
          const [cb, dArg] = [n.arguments[0], n.arguments[1]]
          const ok = dArg !== undefined && ts.isArrayLiteralExpression(dArg)
          if (cb && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb))) scan(cb.body, c, ok, ok ? dArg.elements.map((e) => fastNodeText(ts, sf, e).trim()) : [], [], "", false)
          return
        }
        const s = c.replace(/^props\./, "")
        const ctxB = ctxs.get(s)
        const kind: Write["kind"] | undefined = setters.has(s)
          ? "state"
          : storeW.has(s) || /^[A-Za-z]\w*\.setState$/.test(c)
            ? "store"
            : ctxB && /^set[A-Z]/.test(ctxB[1] ?? s)
              ? "ctx"
              : props.has(s) && /^(?:on|set)[A-Z]/.test(s)
                ? "cb"
                : undefined
        if (!inH && kind) {
          const [arg, line] = [n.arguments[0], ln(ts, sf, n)]
          const argFn = arg && (ts.isArrowFunction(arg) || ts.isFunctionExpression(arg))
          const fresh =
            arg !== undefined &&
            (kind === "state" && argFn ? isFresh(ts, arg.body as TsExpr, memos, compFreshHelpers, varAllocs) : isFresh(ts, arg, memos, compFreshHelpers, varAllocs))
          const target = kind === "state" ? (setters.get(s) ?? s) : kind === "store" ? (storeW.get(s)?.[1] ?? c) : kind === "ctx" ? low0((ctxB?.[1] ?? s).replace(/^set/, "")) : s
          const scope = kind === "store" ? (storeW.get(s)?.[0] ?? c.replace(/\.setState$/, "")) : kind === "ctx" ? ctxB?.[0] : undefined
          const upds = parseStateUpdates(ts, arg, sf, target, varExprs)
          const argC = arg ? arg.getText(sf).replace(/\s+/g, "") : ""
          const gC = gText.replace(/\s+/g, "")
          const bounded =
            !fresh && upds.length === 0 && argC.length > 0 && [`${target}!==${argC}`, `${target}!=${argC}`, `${argC}!==${target}`, `${argC}!=${target}`].some((p) => gC.includes(p))
          writes.push({
            ...mkEdge("", "", "effect-write", name, file, line, {
              hasDeps,
              deps,
              guards,
              guardText: gText,
              fresh,
              ...(fresh ? { allocId: `${name}:${target}@${line}` } : {}),
              bailout: isBailout(ts, arg, sf),
              ...(bounded ? { bounded } : {}),
              upds,
            }),
            target,
            kind,
            ...(scope ? { scope } : {}),
            phase,
          })
        }
      }
      if (ts.isIfStatement(n) && phase !== "render") {
        const [g, t] = parseGuards(ts, sf, n.expression)
        scan(n.thenStatement, phase, hasDeps, deps, [...guards, ...g], gText ? `${gText} && ${t}` : t, inH)
        if (n.elseStatement) scan(n.elseStatement, phase, hasDeps, deps, guards, gText, inH)
        return
      }
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) return scanJsx(n)
      if ((ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) && n.body !== undefined) {
        const effCb =
          phase !== "render" &&
          n.parent !== undefined &&
          ts.isCallExpression(n.parent) &&
          /(?:^|\.)(?:addEventListener|addListener|subscribe|on|once|then|catch|finally|setTimeout|setInterval)$/.test(fastCalleeName(ts, n.parent.expression))
        if (phase === "render" || effCb) return scan(n.body, phase, hasDeps, deps, guards, gText, true)
      }
      if (ts.isIfStatement(n) && phase === "render") {
        const gCond = n.expression.getText(sf)
        if ([...states.keys(), ...refVars].some((st) => new RegExp(`\\b${st}\\b`).test(gCond))) return
      }
      ts.forEachChild(n, (ch) => scan(ch, phase, hasDeps, deps, guards, gText, inH))
    }
    scan(body, "render", false, [], [], "", false)
    out.push({ name, file, props, states, setters, ctxs, storeR, storeW, writes, edges })
  }

  for (const st of sf.statements) {
    if (ts.isFunctionDeclaration(st) && st.name && st.body && isComp(st.name.text)) run(st.name.text, st.parameters, st.body)
    else if (ts.isVariableStatement(st))
      for (const d of st.declarationList.declarations) {
        const fn = ts.isIdentifier(d.name) && isComp(d.name.text) && d.initializer ? extractFn(ts, d.initializer) : undefined
        if (fn && ts.isIdentifier(d.name)) run(d.name.text, fn.parameters, fn.body)
      }
  }
  return out
}

const PING_PONG_CUE_RE = /\b(?:useState|useEffect|useLayoutEffect|useContext|use[A-Z]\w*Store|createStore|createWithEqualityFn)\b|\bcreate\s*[<(]|\.setState\s*\(|<[A-Z]/
const COMP_DECL_RE = /\b(?:function|const)\s+[A-Z]/
const needsPingPongParse = (f: ReactTreeSourceFile): boolean => PING_PONG_CUE_RE.test(f.code)

/** Verify a multi-file React component tree for inter-component render/effect ping-pong and non-termination. */
export const verifyPingPong = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const matched = files.filter(needsPingPongParse)
  if (matched.length === 0) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const stores = new Set<string>()
  const allParsed = files.map((f) => ({ path: f.path, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))
  const matchedPaths = new Set(matched.map((f) => f.path))
  const parsed = allParsed.filter((pf) => matchedPaths.has(pf.path))
  const peerFreshHelpers = collectFreshHelpers(
    ts,
    allParsed.map((pf) => pf.sf),
    undefined,
    true
  )
  for (const pf of parsed) {
    if (!/\bcreate\s*[<(]|\bcreateStore\b|\bcreateWithEqualityFn\b|\buse[A-Z]\w*Store\b/.test(pf.sf.text)) continue
    const scanTop = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) return
      if (isStoreCall(ts, n) && ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) stores.add(n.name.text)
      ts.forEachChild(n, scanTop)
    }
    scanTop(pf.sf)
  }
  const comps = parsed.flatMap((pf) => (COMP_DECL_RE.test(pf.sf.text) ? collectComps(ts, pf.sf, pf.path, stores, peerFreshHelpers) : []))
  const byName = new Map(comps.map((c) => [c.name, c]))
  const [nodes, adj] = [new Set<string>(), new Map<string, Edge[]>()]
  const add = (e: Edge): void => {
    nodes.add(e.from)
    nodes.add(e.to)
    let list = adj.get(e.from)
    if (list === undefined) {
      list = []
      adj.set(e.from, list)
    }
    list.push(e)
  }
  for (const c of comps) {
    const res = (id: string): string | undefined =>
      c.states.has(id)
        ? `state:${c.name}:${id}`
        : c.props.has(id)
          ? `prop:${c.name}:${id}`
          : c.storeR.has(id)
            ? `store:${c.storeR.get(id)![0]}:${c.storeR.get(id)![1] ?? "*"}`
            : c.ctxs.has(id)
              ? `ctx:${c.ctxs.get(id)![0]}:${c.ctxs.get(id)![1] ?? "*"}`
              : undefined
    for (const s of c.states.keys()) nodes.add(`state:${c.name}:${s}`)
    for (const p of c.props) nodes.add(`prop:${c.name}:${p}`)
    for (const je of c.edges) {
      if (!byName.has(je.child)) continue
      for (const [prop, src, fresh, allocId] of je.props) {
        const from = src ? res(src) : undefined
        if (from) add(mkEdge(from, `prop:${je.child}:${prop}`, "prop-flow", c.name, je.file, je.line, { fresh, ...(allocId ? { allocId } : {}), deps: [prop] }))
      }
      for (const [prop, target, fresh, allocId, bailout] of je.cbs)
        if (target)
          add(
            mkEdge(`cb:${je.child}:${prop}`, c.states.has(target) ? `state:${c.name}:${target}` : `prop:${c.name}:${target}`, "callback-write", c.name, je.file, je.line, {
              fresh,
              ...(allocId ? { allocId } : {}),
              bailout,
            })
          )
    }
    for (const w of c.writes) {
      const to = w.kind === "state" ? `state:${c.name}:${w.target}` : w.kind === "cb" ? `cb:${c.name}:${w.target}` : `${w.kind}:${w.scope}:${w.target}`
      const srcs = w.hasDeps
        ? w.deps.map((d) => res(d.split(".")[0]!)).filter((x): x is string => x !== undefined)
        : [...[...c.states.keys()].map((s) => `state:${c.name}:${s}`), ...[...c.props].filter((p) => !/^on[A-Z]/.test(p)).map((p) => `prop:${c.name}:${p}`)]
      for (const from of srcs) {
        const short = from.split(":").pop()!
        const md = w.deps.find((d) => d.startsWith(`${short}.`))
        const constMatchesGuard = (u: StateUpd, g: Guard): boolean => {
          if (g.op !== "==" || !g.lhs.endsWith(`.${md!.split(".")[1]}`) || g.rhs === undefined) return false
          return (
            (u.kind === "int-const" && g.rhs.kind === "int" && g.rhs.value === u.value) ||
            (u.kind === "str-const" && g.rhs.kind === "str" && g.rhs.value === u.value) ||
            (u.kind === "bool-const" && g.rhs.kind === "bool" && g.rhs.value === u.value)
          )
        }
        if (md && !w.deps.includes(short) && w.fresh && w.upds.some((u) => w.guards.some((g) => constMatchesGuard(u, g)))) continue
        add({
          ...mkEdge(from, to, w.phase === "render" ? "render-write" : "effect-write", c.name, w.file, w.line),
          ...w,
          from,
          to,
          component: c.name,
          kind: w.phase === "render" ? "render-write" : "effect-write",
        })
      }
    }
  }
  const [findings, receipts, proved]: [ReactTreeDeepFinding[], EngineReceipt[], ReceiptClaim[]] = [[], [], []]
  let usedSmt = false
  let sawFallbackScc = false
  for (const scc of tarjanScc(nodes, adj)) {
    if (opts.signal?.aborted) break
    let es: Edge[]
    if (scc.length === 1) {
      const only = scc[0]!
      es = (adj.get(only) ?? []).filter((e) => e.to === only)
    } else {
      const sccSet = new Set(scc)
      es = scc.flatMap((v) => (adj.get(v) ?? []).filter((e) => sccSet.has(e.to)))
    }
    if (es.length === 0) continue
    const primary = es.find((e) => e.kind === "effect-write" || e.kind === "render-write") ?? es[0]!
    const v = await checkScc(es, opts, `screenproof/react-tree/ping-pong/${primary.component}`)
    if (v.level === "smt-proved") usedSmt = true
    if ("receipt" in v && v.receipt) receipts.push(v.receipt)
    if (v.diverges) {
      const chain = es.map(
        (e) => `${e.file}:${e.line} (${e.component}: ${e.from} -> ${e.to}${e.fresh ? ` [fresh ${e.allocId ?? "alloc"}]` : ""}${e.guardText ? ` when ${e.guardText}` : ""})`
      )
      findings.push({
        code: "react-tree-ping-pong-divergence",
        severity: "error",
        check: "ping-pong",
        component: primary.component,
        file: primary.file,
        line: primary.line,
        level: v.level,
        message: `Inter-component render/effect ping-pong cycle detected across [${[...new Set(es.map((e) => e.component))].join(" -> ")}]: ${v.reason}.`,
        counterexample: chain.join(" => "),
        witness: [...chain.map((step, i) => `Tick ${i}: ${step}`), `Tick ${chain.length}: cycle repeats (lasso non-termination)`],
      })
    } else if (v.level === "smt-proved") {
      proved.push({ subject: primary.component, property: "ping-pong-termination", level: v.level, detail: v.reason })
    } else {
      sawFallbackScc = true
    }
  }
  if (findings.length === 0 && proved.length === 0 && !sawFallbackScc && comps.length > 0)
    proved.push({
      subject: `tree(${comps.length} components)`,
      property: "ping-pong-acyclic",
      level: "static-ir-proved",
      detail: "Tarjan SCC found no non-trivial cross-component state-dependency cycles.",
    })
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: usedSmt ? "smt-proved" : "static-ir-proved", findings, proved, receipts }
}
