// Real symbolic CSS cascade, calc()/clamp(), and 2.5D stacking-context SMT verifier over (vw, vh, fontScale).
import { extractCss } from "../../../extract/css"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import {
  applyCssProp,
  cmpSpecificity,
  getFixedTrapReasons,
  getStackingReasons,
  lowerCssExprToSmt,
  parseCssRules,
  parseSmtReal,
  selectorMatches,
  TW_PROP_MAP,
  type StyleProps,
} from "./symbolic-css-parse"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface SymbolicCssInput {
  readonly source: string
  readonly css?: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export type SymbolicCssFindingCode = "css-stacking-context-occlusion" | "css-overflow-clip" | "css-fixed-trapped-in-transform"
export interface CegarCssWitness {
  readonly kind: "css-occlusion" | "css-overflow-clip" | "css-fixed-trap"
  readonly viewport: { readonly width: number; readonly height: number; readonly fontScale: number }
  readonly selector: string
}
export interface SymbolicCssFinding {
  readonly code: SymbolicCssFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly selector: string
  readonly message: string
  readonly counterexample?: string
  readonly witness?: { readonly vw: number; readonly vh: number; readonly fontScale: number }
  readonly cegarWitness?: CegarCssWitness
}
export interface SymbolicCssReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SymbolicCssFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

interface DomNode {
  readonly id: number
  readonly tag: string
  readonly line: number
  readonly classes: readonly string[]
  readonly elemId?: string
  readonly role?: string
  readonly text: string
  readonly selector: string
  readonly style: StyleProps
  readonly parent?: DomNode
  readonly children: DomNode[]
  readonly createsStackingContext: boolean
  readonly stackingReasons: readonly string[]
  readonly trapsFixed: boolean
  readonly fixedTrapReasons: readonly string[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "CSS layout and browser paint engine",
    reason: "Symbolic box, calc()/clamp(), and Appendix E stacking-context constraints model declarative geometry in Z3 QF_LRA rather than full Blink/WebKit/Gecko shaping.",
    mitigation: "Replay emitted cegarWitness viewports in the dual-engine browser oracle for pixel-level confirmation.",
  },
]

const extractStringAttr = (ts: TsModule, sf: TsSourceFile, attr: import("typescript").JsxAttribute): string | undefined => {
  if (!attr.initializer) return undefined
  if (ts.isStringLiteral(attr.initializer)) return attr.initializer.text
  if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression) {
    const e = attr.initializer.expression
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return e.text
    if (ts.isTemplateExpression(e)) return [e.head.text, ...e.templateSpans.map((sp) => sp.literal.text)].join(" ")
    if (ts.isCallExpression(e))
      return e.arguments
        .filter((a) => ts.isStringLiteral(a) || ts.isNoSubstitutionTemplateLiteral(a))
        .map((a) => a.getText(sf).slice(1, -1))
        .join(" ")
  }
  return undefined
}

const makeQuery = (extra: string): string =>
  `(set-logic QF_LRA)\n(declare-const vw Real)\n(declare-const vh Real)\n(declare-const fontScale Real)\n(assert (and (>= vw 320.0) (<= vw 2560.0)))\n(assert (and (>= vh 480.0) (<= vh 1440.0)))\n(assert (and (>= fontScale 1.0) (<= fontScale 2.0)))\n${extra}\n(check-sat)\n(get-model)`

const getAncestors = (n: DomNode): DomNode[] => {
  const out: DomNode[] = []
  for (let cur: DomNode | undefined = n; cur; cur = cur.parent) out.unshift(cur)
  return out
}

const isOverlayLike = (n: DomNode): boolean =>
  /(dropdown|popover|tooltip|menu|dialog|modal|listbox|combobox|autocomplete|select)/i.test([n.tag, n.elemId ?? "", n.role ?? "", ...n.classes].join(" ")) ||
  (typeof n.style.zIndex === "number" && n.style.zIndex >= 20)

const isControlLike = (n: DomNode): boolean => n.tag === "button" || n.tag === "a" || n.tag === "input" || n.tag === "select" || n.role === "button"

/** Verify CSS cascade, calc()/clamp() overflow clipping, fixed-in-transform traps, and stacking-context occlusion in Z3 QF_LRA. */
export const verifySymbolicCss = async (input: SymbolicCssInput): Promise<SymbolicCssReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "component.tsx"
  const sf = input.sourceFile ?? getCachedAst(ts, input.astCache, fileName, input.source)
  const cssRules = input.css ? parseCssRules(input.css, extractCss(input.css, fileName).customProperties) : []
  const roots: DomNode[] = []
  const allNodes: DomNode[] = []
  let nextId = 0

  const buildNode = (jsx: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement, parent: DomNode | undefined, text: string): DomNode => {
    const tag = jsx.tagName.getText(sf)
    let classes: string[] = []
    let elemId: string | undefined
    let role: string | undefined
    const inlineProps: [string, string][] = []
    for (const attr of jsx.attributes.properties) {
      if (!ts.isJsxAttribute(attr)) continue
      const k = attr.name.getText(sf)
      if (k === "className" || k === "class") classes = (extractStringAttr(ts, sf, attr) ?? "").split(/\s+/).filter(Boolean)
      else if (k === "id") elemId = extractStringAttr(ts, sf, attr)
      else if (k === "role") role = extractStringAttr(ts, sf, attr)
      else if (
        k === "style" &&
        attr.initializer &&
        ts.isJsxExpression(attr.initializer) &&
        attr.initializer.expression &&
        ts.isObjectLiteralExpression(attr.initializer.expression)
      ) {
        for (const p of attr.initializer.expression.properties)
          if (ts.isPropertyAssignment(p) && (ts.isStringLiteral(p.initializer) || ts.isNumericLiteral(p.initializer)))
            inlineProps.push([p.name.getText(sf).replace(/["']/g, ""), p.initializer.text])
      }
    }
    const style: StyleProps = {}
    for (const c of classes)
      for (const [re, fn] of TW_PROP_MAP) {
        const m = re.exec(c)
        if (m) {
          fn(m, style)
          break
        }
      }
    const anc = parent ? getAncestors(parent) : []
    const winner = new Map<string, { value: string; important: boolean; spec: readonly [number, number, number]; order: number }>()
    for (const r of cssRules) {
      if (!selectorMatches(r.selector, { tag, classes, ...(elemId !== undefined ? { elemId } : {}) }, anc)) continue
      for (const [prop, d] of r.decls) {
        const prev = winner.get(prop)
        if (
          !prev ||
          (d.important && !prev.important) ||
          (d.important === prev.important && (cmpSpecificity(r.specificity, prev.spec) > 0 || (cmpSpecificity(r.specificity, prev.spec) === 0 && r.order > prev.order)))
        ) {
          winner.set(prop, { value: d.value, important: d.important, spec: r.specificity, order: r.order })
        }
      }
    }
    for (const [p, d] of winner) applyCssProp(p, d.value, style)
    for (const [p, v] of inlineProps) applyCssProp(p, v, style)
    const stackingReasons = getStackingReasons(style)
    const fixedTrapReasons = getFixedTrapReasons(style)
    const node: DomNode = {
      id: nextId++,
      tag,
      line: lineOf(sf, jsx),
      classes,
      text,
      style,
      children: [],
      ...(elemId !== undefined ? { elemId } : {}),
      ...(role !== undefined ? { role } : {}),
      ...(parent !== undefined ? { parent } : {}),
      selector: elemId ? `${tag}#${elemId}` : classes.length > 0 ? `${tag}.${classes.slice(0, 2).join(".")}` : tag,
      createsStackingContext: stackingReasons.length > 0,
      stackingReasons,
      trapsFixed: fixedTrapReasons.length > 0,
      fixedTrapReasons,
    }
    allNodes.push(node)
    if (parent) parent.children.push(node)
    else roots.push(node)
    return node
  }

  const visit = (n: TsNode, parent: DomNode | undefined): void => {
    if (ts.isJsxElement(n)) {
      const txt = n.children
        .filter((c) => ts.isJsxText(c))
        .map((c) => c.getText(sf).trim())
        .filter(Boolean)
        .join(" ")
      const cur = buildNode(n.openingElement, parent, txt)
      for (const c of n.children) visit(c, cur)
    } else if (ts.isJsxSelfClosingElement(n)) buildNode(n, parent, "")
    else ts.forEachChild(n, (c) => visit(c, parent))
  }
  visit(sf, undefined)

  const order = new Map<DomNode, number>()
  let oi = 0
  const indexOrder = (n: DomNode): void => {
    order.set(n, oi++)
    for (const c of n.children) indexOrder(c)
  }
  for (const r of roots) indexOrder(r)

  const findings: SymbolicCssFinding[] = []
  const receipts: EngineReceipt[] = []
  let z3Used = false
  const runCheck = async (ruleId: string, expr: string) => {
    const res = await runZ3Smt2(makeQuery(expr), {
      logic: "QF_LRA",
      ruleId,
      z3Path: input.z3Path,
      timeoutMs: input.timeoutMs,
      ...(input.cache !== undefined ? { cache: input.cache } : {}),
      ...(input.signal !== undefined ? { signal: input.signal } : {}),
    })
    if (res.status !== "unavailable") z3Used = true
    if (res.receipt) receipts.push(res.receipt)
    return res
  }

  for (const ov of allNodes) {
    if (!isOverlayLike(ov) || typeof ov.style.zIndex !== "number") continue
    const ovChain = getAncestors(ov)
    for (const bl of allNodes) {
      if (bl === ov || ovChain.includes(bl) || getAncestors(bl).includes(ov)) continue
      if (!bl.createsStackingContext && (!bl.style.position || bl.style.position === "static")) continue
      const blChain = getAncestors(bl)
      let lca = 0
      while (lca < ovChain.length && lca < blChain.length && ovChain[lca] === blChain[lca]) lca += 1
      const sO = ovChain.slice(lca).find((a) => a.createsStackingContext)
      const sB = blChain.slice(lca).find((a) => a.createsStackingContext)
      if (!sO || sO === ov) continue
      const blZ = typeof bl.style.zIndex === "number" ? bl.style.zIndex : 0
      const sOZ = typeof sO.style.zIndex === "number" ? sO.style.zIndex : 0
      const sBZ = sB && typeof sB.style.zIndex === "number" ? sB.style.zIndex : 0
      if (ov.style.zIndex <= blZ || !(sBZ > sOZ || (sBZ === sOZ && (order.get(sB ?? bl) ?? 0) > (order.get(sO) ?? 0)))) continue
      const [ovT, ovH, blT, blH] = [
        lowerCssExprToSmt(ov.style.top, "vh") ?? "0.0",
        lowerCssExprToSmt(ov.style.height, "vh") ?? "40.0",
        lowerCssExprToSmt(bl.style.top, "vh") ?? "0.0",
        lowerCssExprToSmt(bl.style.height, "vh") ?? "48.0",
      ]
      const occExpr = `(assert (and (< ${ovT} (+ ${blT} ${blH})) (< ${blT} (+ ${ovT} ${ovH}))))`
      const res = await runCheck("screenproof/css/occlusion", occExpr)
      if (res.status === "sat" || res.status === "unavailable") {
        const w = { vw: parseSmtReal(res.model, "vw") ?? 320, vh: parseSmtReal(res.model, "vh") ?? 480, fontScale: parseSmtReal(res.model, "fontScale") ?? 1 }
        const usedParts: string[] = []
        if (/\bvw\b/.test(occExpr)) usedParts.push(`vw=${w.vw}`)
        if (/\bvh\b/.test(occExpr)) usedParts.push(`vh=${w.vh}`)
        if (/\bfontScale\b/.test(occExpr)) usedParts.push(`fontScale=${w.fontScale}`)
        const ce =
          usedParts.length > 0 ? usedParts.join(", ") : `${ov.selector} (z-index: ${ov.style.zIndex}) trapped in ${sO.selector} beneath ${bl.selector} (viewport-independent)`
        findings.push({
          code: "css-stacking-context-occlusion",
          severity: "error",
          line: ov.line,
          selector: ov.selector,
          message: `Overlay ${ov.selector} (z-index: ${ov.style.zIndex}) is trapped in stacking context ${sO.selector} (${sO.stackingReasons.join(", ")}) and occluded by ${bl.selector} (z-index: ${blZ}).`,
          counterexample: ce,
          witness: w,
          cegarWitness: { kind: "css-occlusion", viewport: { width: w.vw, height: w.vh, fontScale: w.fontScale }, selector: ov.selector },
        })
        break
      }
    }
  }

  for (const box of allNodes) {
    const clipsX = box.style.overflow === "hidden" || box.style.overflow === "clip" || box.style.overflowX === "hidden" || box.style.overflowX === "clip"
    const clipsY = box.style.overflow === "hidden" || box.style.overflow === "clip" || box.style.overflowY === "hidden" || box.style.overflowY === "clip"
    if (!clipsX && !clipsY) continue
    const boxW = lowerCssExprToSmt(box.style.width ?? box.style.maxWidth, "vw") ?? "vw"
    const boxH = lowerCssExprToSmt(box.style.height ?? box.style.maxHeight, "vh")
    for (const child of box.children) {
      if (!isControlLike(child) && !child.style.minWidth && !child.style.width) continue
      const pad = lowerCssExprToSmt(child.style.paddingX, boxW) ?? "0.0"
      const explicitW = lowerCssExprToSmt(child.style.width, boxW)
      const minW = lowerCssExprToSmt(child.style.minWidth, boxW)
      const textW = child.text.length > 0 ? `(+ (* ${(child.text.length * 9).toFixed(1)} fontScale) (* 2.0 ${pad}))` : undefined
      const childW = explicitW ?? (minW && textW ? `(ite (>= ${minW} ${textW}) ${minW} ${textW})` : (minW ?? textW))
      const childH = lowerCssExprToSmt(child.style.height, "vh")
      const checks: string[] = []
      if (clipsX && childW) checks.push(`(> (+ ${lowerCssExprToSmt(child.style.left, boxW) ?? "0.0"} ${childW}) ${boxW})`)
      if (clipsY && boxH && childH) checks.push(`(> (+ ${lowerCssExprToSmt(child.style.top, "vh") ?? "0.0"} ${childH}) ${boxH})`)
      if (checks.length === 0) continue
      const res = await runCheck("screenproof/css/overflow-clip", `(assert (or ${checks.join(" ")}))`)
      if (res.status === "sat") {
        const w = { vw: parseSmtReal(res.model, "vw") ?? 320, vh: parseSmtReal(res.model, "vh") ?? 480, fontScale: parseSmtReal(res.model, "fontScale") ?? 2 }
        findings.push({
          code: "css-overflow-clip",
          severity: "error",
          line: child.line,
          selector: child.selector,
          message: `Control ${child.selector} is clipped by overflow-hidden container ${box.selector} at vw=${w.vw}, fontScale=${w.fontScale}.`,
          counterexample: `vw=${w.vw}, vh=${w.vh}, fontScale=${w.fontScale}`,
          witness: w,
          cegarWitness: { kind: "css-overflow-clip", viewport: { width: w.vw, height: w.vh, fontScale: w.fontScale }, selector: child.selector },
        })
      }
    }
  }

  for (const node of allNodes) {
    if (node.style.position !== "fixed") continue
    const trap = getAncestors(node)
      .slice(0, -1)
      .find((a) => a.trapsFixed)
    if (!trap) continue
    const res = await runCheck("screenproof/css/fixed-trap", `(assert (< ${lowerCssExprToSmt(trap.style.height, "vh") ?? "(/ vh 2.0)"} vh))`)
    if (res.status === "sat" || res.status === "unavailable") {
      const w = { vw: parseSmtReal(res.model, "vw") ?? 1280, vh: parseSmtReal(res.model, "vh") ?? 720, fontScale: parseSmtReal(res.model, "fontScale") ?? 1 }
      findings.push({
        code: "css-fixed-trapped-in-transform",
        severity: "error",
        line: node.line,
        selector: node.selector,
        message: `position: fixed element ${node.selector} is trapped inside containing block ${trap.selector} (${trap.fixedTrapReasons.join(", ")}).`,
        counterexample: `vw=${w.vw}, vh=${w.vh}, fontScale=${w.fontScale}`,
        witness: w,
        cegarWitness: { kind: "css-fixed-trap", viewport: { width: w.vw, height: w.vh, fontScale: w.fontScale }, selector: node.selector },
      })
    }
  }

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: z3Used ? "smt-proved" : "static-ir-proved", findings, receipts, trustBoundary: TRUST_BOUNDARY }
}
