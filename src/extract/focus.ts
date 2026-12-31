// lemmascript-exempt(io-adapter): Auto-extracts FocusGraph models from dialog/modal/tabIndex/Escape cues in TSX ASTs.
import type { FocusEdge, FocusGraph, FocusNode } from "../check/focus/types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsJsxAttrs = import("typescript").JsxAttributes

/** Extracted `FocusGraph` paired with source metadata. */
export interface ExtractedFocusGraph {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly graph: FocusGraph
}

/** Input options for AST-based focus graph extraction. */
export interface ExtractFocusOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

const MODAL_TAG_NAMES = new Set(["dialog", "Modal", "Dialog", "AlertDialog", "Drawer", "Sheet"])
const FOCUSABLE_TAGS = new Set(["button", "input", "select", "textarea", "summary", "Button", "Input", "Select", "Textarea"])
const CLOSE_LABEL_RE = /\b(close|cancel|dismiss|done)\b/i

let cachedTs: TsModule | null | undefined

const loadTs = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    cachedTs = mod
    return mod
  } catch {
    cachedTs = null
    return undefined
  }
}

const lineOf = (sf: TsSourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

const getAttr = (ts: TsModule, attrs: TsJsxAttrs, name: string): import("typescript").JsxAttribute | undefined => {
  for (const prop of attrs.properties) {
    if (ts.isJsxAttribute(prop) && ts.isIdentifier(prop.name) && prop.name.text === name) return prop
  }
  return undefined
}

const getAttrString = (ts: TsModule, attrs: TsJsxAttrs, name: string): string | undefined => {
  const attr = getAttr(ts, attrs, name)
  if (attr === undefined || attr.initializer === undefined) return undefined
  if (ts.isStringLiteral(attr.initializer)) return attr.initializer.text
  if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression !== undefined) {
    const e = attr.initializer.expression
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return e.text
  }
  return undefined
}

const getAttrBoolOrTrue = (ts: TsModule, attrs: TsJsxAttrs, name: string): boolean => {
  const attr = getAttr(ts, attrs, name)
  if (attr === undefined) return false
  if (attr.initializer === undefined) return true
  if (ts.isStringLiteral(attr.initializer)) return attr.initializer.text === "true"
  if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression !== undefined) {
    return attr.initializer.expression.kind === ts.SyntaxKind.TrueKeyword
  }
  return false
}

const getTabIndex = (ts: TsModule, attrs: TsJsxAttrs): number | undefined => {
  const attr = getAttr(ts, attrs, "tabIndex")
  if (attr === undefined || attr.initializer === undefined) return undefined
  if (ts.isStringLiteral(attr.initializer)) {
    const n = Number(attr.initializer.text)
    return Number.isFinite(n) ? n : undefined
  }
  if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression !== undefined) {
    const e = attr.initializer.expression
    if (ts.isNumericLiteral(e)) return Number(e.text)
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) {
      return -Number(e.operand.text)
    }
  }
  return undefined
}

const isModalElement = (ts: TsModule, tag: string, attrs: TsJsxAttrs): boolean => {
  if (MODAL_TAG_NAMES.has(tag)) return true
  const role = getAttrString(ts, attrs, "role")
  if (role === "dialog" || role === "alertdialog") return true
  if (getAttrBoolOrTrue(ts, attrs, "aria-modal")) return true
  return false
}

const containsEscapeCheck = (node: TsNode): boolean => {
  const text = node.getText()
  return /["']Escape["']|["']Esc["']|keyCode\s*===?\s*27/i.test(text)
}

const containsFocusRestore = (node: TsNode): boolean => {
  const text = node.getText()
  return /\.focus\s*\(|returnFocus|finalFocusRef|returnTarget|restoreFocus/i.test(text)
}

const collectJsxText = (ts: TsModule, node: TsNode): string => {
  if (ts.isJsxText(node)) return node.text
  let acc = ""
  ts.forEachChild(node, (c) => {
    acc += collectJsxText(ts, c)
  })
  return acc
}

interface ChildControl {
  readonly id: string
  readonly line: number
  readonly autoFocus: boolean
  readonly isCloseControl: boolean
  readonly focusable: boolean
}

const findEnclosingFn = (ts: TsModule, node: TsNode, sf: TsSourceFile): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isFunctionDeclaration(cur) || ts.isFunctionExpression(cur) || ts.isArrowFunction(cur) || ts.isMethodDeclaration(cur)) {
      return cur
    }
    cur = cur.parent
  }
  return sf
}

/** Extract `FocusGraph` models from `<dialog>`, `role="dialog"`, `aria-modal="true"`, and modal components in TSX AST. */
export const extractFocusGraphs = async (options: ExtractFocusOptions): Promise<readonly ExtractedFocusGraph[]> => {
  const ts = await loadTs(options.ts)
  if (ts === undefined) return []
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined) return []

  const results: ExtractedFocusGraph[] = []
  let modalIdx = 0

  const analyzeModal = (modalNode: TsNode, tag: string, attrs: TsJsxAttrs, bodyChildren: readonly TsNode[]): void => {
    modalIdx += 1
    const line = lineOf(sf, modalNode.getStart(sf))
    const rawId = getAttrString(ts, attrs, "id") ?? getAttrString(ts, attrs, "aria-label") ?? `${tag}_${modalIdx}`
    const modalId = `modal:${rawId.replaceAll(/[^A-Za-z0-9_-]+/g, "_")}`
    const openerId = `trigger:${modalId}`
    const isNativeDialog = tag === "dialog"
    const scope = findEnclosingFn(ts, modalNode, sf)

    let hasEscapeHandler =
      getAttr(ts, attrs, "onCancel") !== undefined ||
      getAttr(ts, attrs, "onClose") !== undefined ||
      getAttr(ts, attrs, "onEscapeKeyDown") !== undefined ||
      getAttr(ts, attrs, "onOpenChange") !== undefined ||
      isNativeDialog
    const onKeyDown = getAttr(ts, attrs, "onKeyDown")
    if (onKeyDown !== undefined && containsEscapeCheck(onKeyDown)) hasEscapeHandler = true
    if (!hasEscapeHandler && containsEscapeCheck(scope)) hasEscapeHandler = true

    const hasExplicitReturn =
      getAttr(ts, attrs, "finalFocusRef") !== undefined ||
      getAttr(ts, attrs, "returnFocus") !== undefined ||
      getAttr(ts, attrs, "returnTarget") !== undefined ||
      containsFocusRestore(scope)
    const hasReturnTarget = hasExplicitReturn || isNativeDialog

    const controls: ChildControl[] = []
    let ctrlIdx = 0
    const walkBody = (n: TsNode): void => {
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
        const cTag = n.tagName.getText()
        const cAttrs = n.attributes
        const tabIdx = getTabIndex(ts, cAttrs)
        const isAnchor = cTag === "a" && getAttr(ts, cAttrs, "href") !== undefined
        const isFocusable = FOCUSABLE_TAGS.has(cTag) || isAnchor || (tabIdx !== undefined && tabIdx >= 0)
        if (isFocusable) {
          ctrlIdx += 1
          const ariaLabel = getAttrString(ts, cAttrs, "aria-label") ?? ""
          const txt = ts.isJsxOpeningElement(n) && ts.isJsxElement(n.parent) ? collectJsxText(ts, n.parent) : ""
          const onClickAttr = getAttr(ts, cAttrs, "onClick")
          const onClickText = onClickAttr !== undefined ? onClickAttr.getText() : ""
          const isClose = CLOSE_LABEL_RE.test(ariaLabel) || CLOSE_LABEL_RE.test(txt) || /close|dismiss|cancel/i.test(onClickText)
          const label = getAttrString(ts, cAttrs, "id") ?? (ariaLabel.length > 0 ? ariaLabel : `${cTag}_${ctrlIdx}`)
          controls.push({
            id: `${modalId}:${label.replaceAll(/[^A-Za-z0-9_-]+/g, "_")}`,
            line: lineOf(sf, n.getStart(sf)),
            autoFocus: getAttrBoolOrTrue(ts, cAttrs, "autoFocus"),
            isCloseControl: isClose,
            focusable: tabIdx === undefined || tabIdx >= 0,
          })
        }
      }
      ts.forEachChild(n, walkBody)
    }
    for (const child of bodyChildren) walkBody(child)

    const hasCloseControl = controls.some((c) => c.isCloseControl)
    const nodes: FocusNode[] = [
      { id: openerId, kind: "control", focusable: true },
      {
        id: modalId,
        kind: "dialog",
        focusable: false,
        triggerId: openerId,
        ...(hasReturnTarget ? { returnTarget: openerId } : {}),
      },
      ...controls.map((c): FocusNode => ({
        id: c.id,
        kind: "control",
        parent: modalId,
        scope: modalId,
        focusable: c.focusable,
      })),
    ]

    const edges: FocusEdge[] = []
    const firstFocusable = controls.find((c) => c.autoFocus && c.focusable) ?? controls.find((c) => c.focusable)
    if (firstFocusable !== undefined) {
      edges.push({ from: openerId, to: firstFocusable.id, kind: "open" })
      const focusables = controls.filter((c) => c.focusable)
      for (let i = 0; i < focusables.length; i += 1) {
        const cur = focusables[i]!
        const next = focusables[(i + 1) % focusables.length]!
        if (focusables.length > 1) edges.push({ from: cur.id, to: next.id, kind: "tab" })
        if (hasEscapeHandler) edges.push({ from: cur.id, to: openerId, kind: "escape" })
        if (cur.isCloseControl && hasCloseControl) edges.push({ from: cur.id, to: openerId, kind: "close" })
      }
    }

    const graph: FocusGraph = {
      initialFocusId: openerId,
      nodes,
      edges,
    }
    results.push({ name: `${options.filePath}:${line} (${rawId})`, file: options.filePath, line, graph })
  }

  const visit = (node: TsNode): void => {
    if (ts.isJsxElement(node)) {
      const tag = node.openingElement.tagName.getText()
      if (isModalElement(ts, tag, node.openingElement.attributes)) {
        analyzeModal(node, tag, node.openingElement.attributes, node.children)
        return
      }
    }
    if (ts.isJsxSelfClosingElement(node)) {
      const tag = node.tagName.getText()
      if (isModalElement(ts, tag, node.attributes)) {
        analyzeModal(node, tag, node.attributes, [])
        return
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return results
}
