import type { EngineReceipt, ProofLevel, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { missingSystemEvidence } from "./evidence"
import { collectCssAtoms, extractJsxTrees, lowerStyleTree, parentsOf, type DomNode } from "./symbolic-css-dom"
import { lowerCssExprToSmt, parseCssRules, parseSmtReal } from "./symbolic-css-parse"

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
  readonly level: ProofLevel
  readonly line: number
  readonly selector: string
  readonly message: string
  readonly counterexample?: string
  readonly witness?: { readonly vw: number; readonly vh: number; readonly fontScale: number }
  readonly cegarWitness?: CegarCssWitness
}
export interface SymbolicCssReport {
  readonly ok: boolean
  readonly checked: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SymbolicCssFinding[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const CODES = ["css-stacking-context-occlusion", "css-overflow-clip", "css-fixed-trapped-in-transform"] as const
const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "CSS layout and browser paint engine",
    reason:
      "Checks cover each static JSX root and supplied stylesheet separately. The geometry uses explicit boxes, supported stacking and CSS media conditions, standard utility breakpoints, no external styles, and a 16px root font before font scaling. SMT viewports range from 320–2560px wide, 480–1440px high and 1–2× font scale.",
    mitigation: "Replay viewport witnesses in the browser and inspect stylesheet, containing block and paint assumptions.",
  },
]
const VIEWPORT = "(>= vw 320) (<= vw 2560) (>= vh 480) (<= vh 1440) (>= fontScale 1) (<= fontScale 2)"

const pos = (n: DomNode): string => n.style.position ?? "static"
const isOverlay = (n: DomNode): boolean =>
  /(?:dropdown|popover|tooltip|menu|dialog|modal|listbox|combobox|autocomplete|select|overlay)/i.test([n.tag, n.elemId ?? "", n.role ?? "", ...n.classes].join(" ")) ||
  (typeof n.style.zIndex === "number" && n.style.zIndex >= 20)

const min = (a: string, b: string): string => `(ite (< ${a} ${b}) ${a} ${b})`
const max = (a: string, b: string): string => `(ite (> ${a} ${b}) ${a} ${b})`

const contentSize = (node: DomNode, axis: "x" | "y", basis: string | undefined): string | undefined => {
  const { style } = node
  const [size, minSize, maxSize] = axis === "x" ? [style.width, style.minWidth, style.maxWidth] : [style.height, style.minHeight, style.maxHeight]
  const lower = (value: string | undefined) => lowerCssExprToSmt(value, basis ?? "unknownBasis")
  if (!size || style.geometryUnknown || style.paddingX !== undefined || node.dynamic) return undefined
  let result = lower(size)
  if (!result) return undefined
  if (maxSize !== undefined && maxSize !== "none") {
    const limit = lower(maxSize)
    if (!limit) return undefined
    result = min(result, limit)
  }
  if (minSize !== undefined && minSize !== "auto") {
    const limit = lower(minSize)
    if (!limit) return undefined
    result = max(result, limit)
  }
  return result.includes("unknownBasis") ? undefined : max("0", result)
}

const offset = (raw: string | undefined, basis: string | undefined): string | undefined => {
  const expression = lowerCssExprToSmt(raw, basis ?? "unknownBasis")
  return expression?.includes("unknownBasis") ? undefined : expression
}
const clips = (n: DomNode, axis: "x" | "y"): boolean => {
  const value = (axis === "x" ? n.style.overflowX : n.style.overflowY) ?? n.style.overflow
  return value === "hidden" || value === "clip"
}
const geometryChanged = (n: DomNode): boolean =>
  n.style.geometryUnknown === true ||
  n.style.paddingX !== undefined ||
  (n.style.transform !== undefined && n.style.transform !== "none") ||
  (n.style.display !== undefined && !["block", "inline-block", "inline"].includes(n.style.display))

const clippingAxis = (box: DomNode, child: DomNode, axis: "x" | "y", first: boolean): string | undefined => {
  if (geometryChanged(box) || geometryChanged(child) || pos(child) === "fixed" || pos(child) === "sticky") return undefined
  if (pos(child) === "absolute" && pos(box) === "static" && box.fixedTrap.length === 0) return undefined
  if (pos(child) !== "absolute" && !first) return undefined
  const parent = box.parent ? contentSize(box.parent, axis, undefined) : undefined
  const extent = contentSize(box, axis, parent)
  const wanted = contentSize(child, axis, extent)
  if (!extent || !wanted) return undefined
  const inset = axis === "x" ? child.style.left : child.style.top
  const start = pos(child) === "static" || (pos(child) === "relative" && inset === undefined) ? "0" : offset(inset, extent)
  if (!start) return undefined
  return `(and (> ${wanted} 0) (or (< ${start} 0) (> (+ ${start} ${wanted}) ${extent})))`
}

interface Bounds {
  readonly x: string
  readonly y: string
  readonly width: string
  readonly height: string
}
const viewportBox = (node: DomNode): Bounds | undefined => {
  const parents = parentsOf(node)
  if (node.dynamic || geometryChanged(node) || parents.some((n) => n.dynamic || geometryChanged(n))) return undefined
  const containing = parents.reverse().find((n) => n.fixedTrap.length > 0 || (pos(node) === "absolute" && pos(n) !== "static"))
  if (pos(node) !== "fixed" && pos(node) !== "absolute") return undefined
  const outer = containing ? viewportBox(containing) : { x: "0", y: "0", width: "vw", height: "vh" }
  if (!outer) return undefined
  const { style } = node
  const x = offset(style.left, outer.width)
  const y = offset(style.top, outer.height)
  const width = contentSize(node, "x", outer.width)
  const height = contentSize(node, "y", outer.height)
  return x && y && width && height ? { x: `(+ ${outer.x} ${x})`, y: `(+ ${outer.y} ${y})`, width, height } : undefined
}

const intersects = (a: Bounds, b: Bounds): string =>
  `(and (> ${a.width} 0) (> ${a.height} 0) (> ${b.width} 0) (> ${b.height} 0) (< ${a.x} (+ ${b.x} ${b.width})) (< ${b.x} (+ ${a.x} ${a.width})) (< ${a.y} (+ ${b.y} ${b.height})) (< ${b.y} (+ ${a.y} ${a.height})))`

const stackLevel = (n: DomNode): number => (pos(n) !== "static" && typeof n.style.zIndex === "number" ? n.style.zIndex : 0)
const opaqueBackground = (n: DomNode): boolean => {
  const paint = n.style.background?.trim().toLowerCase() ?? ""
  return (
    /^(?:#[0-9a-f]{3}|#[0-9a-f]{6}|black|white|red|blue|green|yellow|gray|grey)$/.test(paint) &&
    [...parentsOf(n), n].every((a) => (a.style.opacity ?? 1) >= 1 && (a.style.filter === undefined || a.style.filter === "none"))
  )
}

const witnessFromModel = (model: string | undefined) => {
  const vw = parseSmtReal(model, "vw")
  const vh = parseSmtReal(model, "vh")
  const fontScale = parseSmtReal(model, "fontScale")
  return vw !== undefined && vh !== undefined && fontScale !== undefined ? { vw, vh, fontScale } : undefined
}

/** Check static containing blocks and solve supported box obligations in QF_LRA. */
export const verifySymbolicCss = async (input: SymbolicCssInput): Promise<SymbolicCssReport> => {
  const fileName = input.fileName ?? "component.tsx"
  const findings: SymbolicCssFinding[] = []
  const incomplete: ReceiptFinding[] = []
  const receipts: EngineReceipt[] = []
  let smt = false
  let checked = false
  const problem = (code: SymbolicCssFindingCode, line: number, message: string): void => {
    if (!incomplete.some((f) => f.code === `deep/systems/${code}` && f.location === `${fileName}:${line}` && f.message === message))
      incomplete.push(missingSystemEvidence(fileName, line, code, message))
  }
  const result = (): SymbolicCssReport => ({
    ok: findings.length === 0,
    checked,
    proofLevel: smt ? "smt-proved" : checked ? "static-ir-proved" : "unverified",
    findings,
    incomplete,
    receipts,
    trustBoundary: TRUST_BOUNDARY,
  })
  const ts = await loadTypeScript()
  if (!ts) {
    for (const code of CODES) problem(code, 1, "TypeScript source parser is unavailable.")
    return result()
  }
  const sf = input.sourceFile ?? getCachedAst(ts, input.astCache, fileName, input.source)
  const trees = extractJsxTrees(ts, sf)
  if (trees.length === 0) return result()
  if (input.signal?.aborted) {
    for (const code of CODES) problem(code, trees[0]?.[0]?.line ?? 1, "CSS verification was interrupted.")
    return result()
  }
  const { rules, unsupported } = parseCssRules(input.css ?? "")
  const solve = async (code: SymbolicCssFindingCode, node: DomNode, condition: string, media: readonly string[], message: string, kind: CegarCssWitness["kind"]): Promise<void> => {
    if (findings.some((f) => f.code === code && f.line === node.line && f.selector === node.selector)) return
    if (unsupported.length > 0) {
      problem(code, node.line, `Unsupported CSS rule or selector affects cascade: ${unsupported[0]}.`)
      return
    }
    const query = [
      "(set-logic QF_LRA)",
      "(declare-const vw Real)",
      "(declare-const vh Real)",
      "(declare-const fontScale Real)",
      `(assert (and ${VIEWPORT} ${media.join(" ")} ${condition}))`,
      "(check-sat)",
      "(get-model)",
    ].join("\n")
    const res = await runZ3Smt2(query, {
      logic: "QF_LRA",
      ruleId: `deep/systems/${code}`,
      z3Path: input.z3Path,
      timeoutMs: input.timeoutMs,
      ...(input.cache ? { cache: input.cache } : {}),
      ...(input.signal ? { signal: input.signal } : {}),
    })
    if (res.receipt) receipts.push(res.receipt)
    if (res.status !== "sat" && res.status !== "unsat") {
      problem(code, node.line, `CSS obligation was ${res.status}${res.reason ? `: ${res.reason}` : ""}.`)
      return
    }
    smt = true
    checked = true
    if (res.status === "unsat") return
    const witness = witnessFromModel(res.model)
    if (!witness) {
      problem(code, node.line, "Z3 reported satisfiable CSS constraints without a decodable viewport model.")
      return
    }
    const { vw, vh, fontScale } = witness
    findings.push({
      code,
      severity: "error",
      level: "smt-proved",
      selector: node.selector,
      line: node.line,
      message,
      witness,
      counterexample: media.length || /\b(?:vw|vh|fontScale)\b/.test(condition) ? `vw=${vw}, vh=${vh}, fontScale=${fontScale}` : `${message} The overlap is viewport-independent.`,
      cegarWitness: { kind, selector: node.selector, viewport: { width: vw, height: vh, fontScale } },
    })
  }
  const recordStructural = (code: SymbolicCssFindingCode, node: DomNode): boolean => {
    if (unsupported.length > 0) {
      problem(code, node.line, `Unsupported CSS rule or selector affects cascade: ${unsupported[0]}.`)
      return false
    }
    if (node.dynamic) {
      problem(code, node.line, `Cascade or JSX position of ${node.selector} is dynamic.`)
      return false
    }
    checked = true
    return true
  }
  for (const tree of trees) {
    const atoms = collectCssAtoms(tree, rules)
    if (atoms.length > 7) {
      for (const code of CODES) problem(code, tree[0]!.line, `CSS condition partition exceeds the 7-predicate bound (${atoms.length} predicates).`)
      continue
    }
    for (let mask = 0; mask < 2 ** atoms.length; mask += 1) {
      const active = new Set(atoms.filter((_, index) => Math.floor(mask / 2 ** index) % 2 !== 0))
      const media = atoms.map((atom) => (active.has(atom) ? atom : `(not ${atom})`))
      const nodes = lowerStyleTree(tree, rules, active)
      if (unsupported.length > 0 && /\b(?:fixed|z-index|overflow)\b/.test(input.css ?? "")) {
        for (const code of CODES) problem(code, tree[0]!.line, `Unsupported CSS rule or selector affects cascade: ${unsupported[0]}.`)
        continue
      }
      for (const node of nodes) {
        if (node.dynamic && (node.inline.size > 0 || (input.css !== undefined && rules.length > 0)))
          for (const code of CODES) problem(code, node.line, `Cannot lower dynamic cascade or JSX for ${node.selector}.`)
        if (!node.visible) continue
        const ancestry = parentsOf(node)
        if (pos(node) === "fixed" && recordStructural("css-fixed-trapped-in-transform", node)) {
          const trap = ancestry.findLast((a) => a.fixedTrap.length > 0)
          if (trap) {
            const message = `Fixed element ${node.selector} uses ancestor ${trap.selector} as its containing block (${trap.fixedTrap.join(", ")}).`
            if (media.length > 0) await solve("css-fixed-trapped-in-transform", node, "true", media, message, "css-fixed-trap")
            else if (!findings.some((f) => f.code === "css-fixed-trapped-in-transform" && f.selector === node.selector && f.line === node.line))
              findings.push({
                code: "css-fixed-trapped-in-transform",
                severity: "error",
                level: "static-ir-proved",
                line: node.line,
                selector: node.selector,
                message,
                counterexample: `${node.selector} → containing block ${trap.selector}`,
              })
          }
        }
        const box = node.parent
        if (box && (clips(box, "x") || clips(box, "y"))) {
          const first = nodes.find((candidate) => candidate.parent === box) === node
          for (const axis of ["x", "y"] as const) {
            if (!clips(box, axis)) continue
            const check = clippingAxis(box, node, axis, first)
            if (check)
              await solve(
                "css-overflow-clip",
                node,
                check,
                media,
                `Box ${node.selector} extends beyond clipping ancestor ${box.selector} on the ${axis} axis.`,
                "css-overflow-clip"
              )
            else problem("css-overflow-clip", node.line, `Cannot derive ${axis} bounds of ${node.selector} and ${box.selector} from explicit sizes and supported flow.`)
          }
        }
        if (!isOverlay(node) || typeof node.style.zIndex !== "number") continue
        if (!recordStructural("css-stacking-context-occlusion", node)) continue
        const own = [...ancestry, node]
        for (const blocker of nodes) {
          if (!blocker.visible || blocker === node || own.includes(blocker)) continue
          const other = [...parentsOf(blocker), blocker]
          if (other.includes(node)) continue
          const common = own.findIndex((ancestor, index) => ancestor !== other[index])
          const overlayContext = own.slice(common).find((candidate) => candidate.context.length > 0)
          const blockerContext = other.slice(common).find((candidate) => candidate.context.length > 0)
          if (!overlayContext || overlayContext === node || !blockerContext || stackLevel(node) <= stackLevel(blocker)) continue
          const delta = stackLevel(blockerContext) - stackLevel(overlayContext)
          if (delta < 0 || (delta === 0 && blockerContext.index < overlayContext.index)) continue
          const a = viewportBox(node)
          const b = viewportBox(blocker)
          if (!a || !b || !opaqueBackground(blocker)) {
            problem(
              "css-stacking-context-occlusion",
              node.line,
              `Paint order places ${blocker.selector} above ${node.selector}; explicit box geometry and opaque paint are required to establish occlusion.`
            )
            continue
          }
          await solve(
            "css-stacking-context-occlusion",
            node,
            intersects(a, b),
            media,
            `Overlay ${node.selector} is below ${blocker.selector} because of stacking context ${overlayContext.selector}.`,
            "css-occlusion"
          )
        }
      }
    }
  }
  return result()
}
