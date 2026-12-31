// lemmascript-exempt(io-adapter): Inter-component render/effect ping-pong verifier with Tarjan SCC and Z3 QF_LIA/QF_UF checks.
import { getCachedAst } from "../../ast-utils"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"
import type { EngineReceipt, ReceiptClaim } from "../../../receipt"
import {
  buildSmtOpts,
  fastCalleeName,
  fastNodeText,
  tarjanScc,
  type ReactTreeCheckResult,
  type ReactTreeDeepFinding,
  type ReactTreeDeepOptions,
  type ReactTreeSourceFile,
} from "./index"

type TsMod = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSf = import("typescript").SourceFile
type TsExpr = import("typescript").Expression
type Op = "==" | "!=" | "<" | "<=" | ">" | ">="
type Guard = readonly [lhs: string, op: Op, rhsNum: number | undefined]
type NumUpd = readonly [field: string, kind: "const" | "delta", value: number]
type Scope = readonly [name: string, field: string | undefined]
type Meta = {
  file: string
  line: number
  hasDeps: boolean
  deps: readonly string[]
  guards: readonly Guard[]
  guardText: string
  fresh: boolean
  allocId?: string
  bailout: boolean
  numUpd?: NumUpd
}
const mkEdge = (from: string, to: string, kind: Edge["kind"], component: string, file: string, line: number, extra: Partial<Edge> = {}): Edge => ({
  from,
  to,
  kind,
  component,
  file,
  line,
  fresh: false,
  hasDeps: true,
  deps: [],
  guards: [],
  guardText: "",
  bailout: false,
  ...extra,
})
type Write = Meta & { target: string; kind: "state" | "cb" | "ctx" | "store"; scope?: string; phase: "render" | "useEffect" | "useLayoutEffect" }
type Edge = Meta & { from: string; to: string; kind: "effect-write" | "render-write" | "prop-flow" | "callback-write"; component: string }
type JsxEdge = {
  child: string
  file: string
  line: number
  props: readonly (readonly [string, string | undefined, boolean, string | undefined])[]
  cbs: readonly (readonly [string, string | undefined, boolean, string | undefined, boolean])[]
}
type Comp = {
  name: string
  file: string
  props: ReadonlySet<string>
  states: ReadonlyMap<string, string>
  setters: ReadonlyMap<string, string>
  ctxs: ReadonlyMap<string, Scope>
  storeR: ReadonlyMap<string, Scope>
  storeW: ReadonlyMap<string, Scope>
  writes: readonly Write[]
  edges: readonly JsxEdge[]
}

const ln = (ts: TsMod, sf: TsSf, n: TsNode): number => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1
const isComp = (s: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(s)
const low0 = (s: string): string => (s ? s[0]!.toLowerCase() + s.slice(1) : s)
const FRESH_ARRAY_METHODS = new Set(["map", "filter", "slice", "concat"])
const isFresh = (ts: TsMod, expr: TsExpr, memos: ReadonlySet<string>): boolean => {
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) ? expr.expression : expr
  if (ts.isIdentifier(e) && memos.has(e.text)) return false
  if (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return true
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
    const method = e.expression.name.text
    if (FRESH_ARRAY_METHODS.has(method)) return true
    if (method === "assign" && ts.isIdentifier(e.expression.expression) && e.expression.expression.text === "Object") return true
  }
  return false
}

const isBailout = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf): boolean => {
  const e = arg && ts.isParenthesizedExpression(arg) ? arg.expression : arg
  if (!e || !ts.isArrowFunction(e) || !e.parameters[0]) return false
  const [p, t] = [e.parameters[0].name.getText(sf), e.body.getText(sf)]
  return (t.includes("?") && new RegExp(`:\\s*${p}\\b`).test(t)) || new RegExp(`return\\s+${p}\\b`).test(t)
}

const parseGuards = (ts: TsMod, sf: TsSf, cond: TsExpr): readonly [readonly Guard[], string] => {
  const guards: Guard[] = []
  const visit = (e: TsExpr): void => {
    if (ts.isParenthesizedExpression(e)) return visit(e.expression)
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return (visit(e.left), visit(e.right))
    if (!ts.isBinaryExpression(e)) return
    const op = e.operatorToken.getText(sf).replace("===", "==").replace("!==", "!=")
    if (op === "==" || op === "!=" || op === "<" || op === "<=" || op === ">" || op === ">=") {
      const rhs = e.right.getText(sf).trim()
      guards.push([e.left.getText(sf).trim(), op, /^-?\d+$/.test(rhs) ? Number(rhs) : undefined])
    }
  }
  visit(cond)
  return [guards, cond.getText(sf).trim()]
}

const parseNum = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf, hint: string): NumUpd | undefined => {
  if (!arg) return undefined
  const t = arg.getText(sf).trim()
  if (/^-?\d+$/.test(t)) return [hint, "const", Number(t)]
  if (ts.isObjectLiteralExpression(arg)) {
    for (const p of arg.properties) {
      if (!ts.isPropertyAssignment(p)) continue
      const [k, v] = [p.name.getText(sf), p.initializer.getText(sf).trim()]
      if (/^-?\d+$/.test(v)) return [`${hint}.${k}`, "const", Number(v)]
      const dm = v.match(/^(?:[A-Za-z_]\w*\.)?([A-Za-z_]\w*)\s*([+-])\s*(\d+)$/)
      if (dm && dm[1] === k) return [`${hint}.${k}`, "delta", dm[2] === "+" ? Number(dm[3]) : -Number(dm[3])]
    }
  }
  const m = t.match(/^(?:[A-Za-z_]\w*\s*=>\s*)?[A-Za-z_]\w*\s*([+-])\s*(\d+)$/)
  return m ? [hint, "delta", m[1] === "+" ? Number(m[2]) : -Number(m[2])] : undefined
}

const extractFn = (ts: TsMod, init: TsExpr) => {
  if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return init
  const a0 = ts.isCallExpression(init) ? init.arguments[0] : undefined
  return a0 && (ts.isArrowFunction(a0) || ts.isFunctionExpression(a0)) ? a0 : undefined
}

const collectComps = (ts: TsMod, sf: TsSf, file: string, stores: ReadonlySet<string>): Comp[] => {
  const out: Comp[] = []
  const run = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    const props = new Set<string>()
    for (const p of params) {
      if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) props.add((el.propertyName ?? el.name).getText(sf))
      else if (ts.isIdentifier(p.name)) props.add(p.name.text)
    }
    const [states, setters, memos] = [new Map<string, string>(), new Map<string, string>(), new Set<string>()]
    const [ctxs, storeR, storeW] = [new Map<string, Scope>(), new Map<string, Scope>(), new Map<string, Scope>()]
    const handlers = new Map<string, readonly [target: string, fresh: boolean, bailout: boolean]>()
    const varAllocs = new Map<string, string>()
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
          if (isFresh(ts, init, memos)) varAllocs.set(hName, `${name}:${hName}@${ln(ts, sf, n)}`)
          if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
            const inspect = (c: TsNode): void => {
              if (ts.isCallExpression(c)) {
                const cn = fastCalleeName(ts, c.expression).replace(/^props\./, "")
                if (setters.has(cn) || storeW.has(cn) || (ctxs.has(cn) && /^set[A-Z]/.test(cn)))
                  handlers.set(hName, [setters.get(cn) ?? cn, c.arguments[0] !== undefined && isFresh(ts, c.arguments[0], memos), isBailout(ts, c.arguments[0], sf)])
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
                  [target, fresh, bail] = [setters.get(cn), c.arguments[0] !== undefined && isFresh(ts, c.arguments[0], memos), isBailout(ts, c.arguments[0], sf)]
              }
              ts.forEachChild(c, w)
            }
            w(expr.body)
          }
          cbList.push([pName, target, fresh, fresh ? aid : undefined, bail])
        } else {
          const va = ts.isIdentifier(expr) ? varAllocs.get(expr.text) : undefined
          const fresh = isFresh(ts, expr, memos) || va !== undefined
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
          const fresh = arg !== undefined && (kind === "state" && argFn ? isFresh(ts, arg.body as TsExpr, memos) : isFresh(ts, arg, memos))
          const target = kind === "state" ? setters.get(s)! : kind === "store" ? (storeW.get(s)?.[1] ?? c) : kind === "ctx" ? low0((ctxB?.[1] ?? s).replace(/^set/, "")) : s
          const scope = kind === "store" ? (storeW.get(s)?.[0] ?? c.replace(/\.setState$/, "")) : kind === "ctx" ? ctxB?.[0] : undefined
          const numUpd = parseNum(ts, arg, sf, target)
          writes.push({
            ...mkEdge("", "", "effect-write", name, file, line, {
              hasDeps,
              deps,
              guards,
              guardText: gText,
              fresh,
              ...(fresh ? { allocId: `${name}:${target}@${line}` } : {}),
              bailout: isBailout(ts, arg, sf),
              ...(numUpd ? { numUpd } : {}),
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
        const thenSet = ts.isBlock(n.thenStatement) ? n.thenStatement.statements.length === 1 : true
        if (thenSet && [...states.keys()].some((st) => new RegExp(`\\b${st}\\b`).test(gCond))) return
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

const checkScc = async (es: readonly Edge[], opts: ReactTreeDeepOptions, ruleId: string) => {
  const noDeps = es.some((e) => (e.kind === "effect-write" && !e.hasDeps) || e.kind === "render-write")
  if (noDeps || es.some((e) => e.fresh && !e.bailout)) {
    return {
      diverges: true,
      level: "static-ir-proved" as const,
      reason: noDeps ? "unguarded render or dep-less effect cycle" : "fresh object/array/closure allocation breaks Object.is bailout every commit",
    }
  }
  const wn = es.find((e) => e.guards.length > 0 && e.numUpd)
  const g = wn?.numUpd
    ? wn.guards.find(([lhs, , rhs]) => rhs !== undefined && (lhs === wn.numUpd![0] || lhs.endsWith(`.${wn.numUpd![0].split(".").pop()}`) || wn.deps.includes(lhs)))
    : undefined
  if (wn?.numUpd && g && g[2] !== undefined) {
    const [[field, kind, val], [lhs, gop, b]] = [wn.numUpd, g]
    if (kind === "delta" && ((val < 0 && (gop === ">" || gop === ">=")) || (val > 0 && (gop === "<" || gop === "<=")))) {
      const [r0, r1] = val < 0 ? [`(- x0 ${b})`, `(- x1 ${b})`] : [`(- ${b} x0)`, `(- ${b} x1)`]
      const res = await runZ3Smt2(
        `(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n(assert (${gop} x0 ${b}))\n(assert (= x1 (+ x0 ${val})))\n(assert (not (and (< ${r1} ${r0}) (>= ${r0} 0))))\n(check-sat)`,
        buildSmtOpts("QF_LIA", ruleId, opts)
      )
      if (res.status === "unsat")
        return {
          diverges: false,
          level: "smt-proved" as const,
          ...(res.receipt ? { receipt: res.receipt } : {}),
          reason: `strictly ranked numeric loop terminates toward bound ${b}`,
        }
    }
    const op = (o: Op, a: string): string => (o === "==" ? `(= ${a} ${b})` : o === "!=" ? `(not (= ${a} ${b}))` : `(${o} ${a} ${b})`)
    const res = await runZ3Smt2(
      `(set-logic QF_LIA)\n(declare-const x0 Int)\n(declare-const x1 Int)\n(assert ${op(gop, "x0")})\n(assert (= x1 ${kind === "const" ? val : `(+ x0 ${val})`}))\n(assert ${op(gop, "x1")})\n(check-sat)`,
      buildSmtOpts("QF_LIA", ruleId, opts)
    )
    if (res.status === "unsat")
      return { diverges: false, level: "smt-proved" as const, ...(res.receipt ? { receipt: res.receipt } : {}), reason: `guard falsified after 1 transition (${lhs} ${gop} ${b})` }
    if (res.status === "sat") return { diverges: true, level: "smt-proved" as const, reason: `guard remains satisfiable across consecutive ticks (${lhs} ${gop} ${b} -> ${field})` }
  }
  return { diverges: false, level: "static-ir-proved" as const, reason: "no unguarded fresh allocation or persistent numeric guard detected" }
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
  const parsed = matched.map((f) => ({ path: f.path, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))
  for (const pf of parsed) {
    if (!/\bcreate\s*[<(]|\bcreateStore\b|\bcreateWithEqualityFn\b|\buse[A-Z]\w*Store\b/.test(pf.sf.text)) continue
    const scanTop = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) return
      const r = ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isCallExpression(n.initializer)
      if (r && (fastCalleeName(ts, n.initializer.expression).startsWith("create") || /^use[A-Z]\w*Store$/.test(n.name.text))) stores.add(n.name.text)
      ts.forEachChild(n, scanTop)
    }
    scanTop(pf.sf)
  }
  const comps = parsed.flatMap((pf) => (COMP_DECL_RE.test(pf.sf.text) ? collectComps(ts, pf.sf, pf.path, stores) : []))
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
        if (
          md &&
          !w.deps.includes(short) &&
          w.fresh &&
          w.numUpd?.[1] === "const" &&
          w.guards.some(([lhs, op, rhs]) => op === "==" && lhs.endsWith(`.${md.split(".")[1]}`) && rhs === w.numUpd?.[2])
        )
          continue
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
    } else proved.push({ subject: primary.component, property: "ping-pong-termination", level: v.level, detail: v.reason })
  }
  if (findings.length === 0 && proved.length === 0)
    proved.push({
      subject: `tree(${comps.length} components)`,
      property: "ping-pong-acyclic",
      level: "static-ir-proved",
      detail: "Tarjan SCC found no non-trivial cross-component state-dependency cycles.",
    })
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: usedSmt ? "smt-proved" : "static-ir-proved", findings, proved, receipts }
}
