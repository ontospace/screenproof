// lemmascript-exempt(io-adapter): P19 AST sink/source classification and comment-annotation helpers.
import type { TaintSinkKind } from "./lattice"

export type TsModule = typeof import("typescript")

/** Return the 1-indexed line number for an AST offset. */
export const getLine = (sf: import("typescript").SourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

/** Flatten an identifier / property / literal element access callee expression to dotted form. */
export const calleeName = (ts: TsModule, expr: import("typescript").Expression): string => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) return `${calleeName(ts, expr.expression)}.${expr.name.text}`
  if (ts.isElementAccessExpression(expr) && ts.isStringLiteral(expr.argumentExpression)) {
    return `${calleeName(ts, expr.expression)}.${expr.argumentExpression.text}`
  }
  return ""
}

/** Map a callee expression name to a P19 sink kind and checked argument indices. */
export const detectSink = (name: string): { readonly kind: TaintSinkKind; readonly argIndices: readonly number[] } | undefined => {
  if (/^console\.(log|info|debug|warn|error|trace|dir)$/.test(name)) return { kind: "console", argIndices: [0, 1, 2, 3] }
  if (/^(window\.)?(localStorage|sessionStorage)\.setItem$/.test(name)) return { kind: "storage", argIndices: [0, 1] }
  if (/^(Sentry|sentry)\.(captureMessage|captureException|captureEvent|setExtra|setContext|addBreadcrumb|setUser)$/.test(name)) {
    return { kind: "error-reporting", argIndices: [0, 1] }
  }
  if (/^(analytics|mixpanel|amplitude)\.(track|identify|page|logEvent)$/.test(name) || name === "posthog.capture" || name === "gtag" || name === "navigator.sendBeacon") {
    return { kind: "analytics", argIndices: [0, 1] }
  }
  if (/^(window\.)?location\.(assign|replace)$/.test(name) || /^(window\.)?history\.(pushState|replaceState)$/.test(name) || /\.searchParams\.(set|append)$/.test(name)) {
    return { kind: "url", argIndices: [0, 1, 2] }
  }
  if (name === "fetch" || /^(window\.)?fetch$/.test(name) || /^axios\.(get|post|put|patch|delete)$/.test(name)) {
    return { kind: "url", argIndices: [0] }
  }
  return undefined
}

/** Return true when a callee performs an outbound network or beacon request. */
export const isNetworkCall = (name: string): boolean =>
  name === "fetch" ||
  /^(window\.)?fetch$/.test(name) ||
  name === "navigator.sendBeacon" ||
  /^axios\.(get|post|put|patch|delete|request)$/.test(name) ||
  /\.send$/.test(name) ||
  /^(analytics|mixpanel|amplitude)\.(track|identify|page|logEvent)$/.test(name) ||
  name === "posthog.capture" ||
  name === "gtag"

const isPreSubmitAttr = (name: string): boolean => name === "onChange" || name === "onInput" || name === "onKeyUp" || name === "onKeyDown"

/** Return the audit reference from a nearby `@screenproof-declassify <ref>` comment, if present. */
export const hasInlineDeclassifyComment = (source: string, pos: number): string | undefined => {
  const start = Math.max(0, source.lastIndexOf("\n", Math.max(0, pos - 1)) - 120)
  const slice = source.slice(start, pos + 4)
  const match = /@screenproof-declassify\s+([a-zA-Z0-9_.:-]+)/.exec(slice)
  return match?.[1]
}

/** Return true for `event.target.value` / `event.currentTarget.value` accesses. */
export const isFormValueAccess = (ts: TsModule, node: import("typescript").Node): boolean => {
  if (!ts.isPropertyAccessExpression(node) || node.name.text !== "value") return false
  const recv = node.expression
  if (!ts.isPropertyAccessExpression(recv)) return false
  return recv.name.text === "target" || recv.name.text === "currentTarget"
}

/** Concatenate leading comments attached to an AST node. */
export const collectLeadingComment = (ts: TsModule, sf: import("typescript").SourceFile, node: import("typescript").Node): string => {
  const ranges = ts.getLeadingCommentRanges(sf.text, node.getFullStart()) ?? []
  return ranges.map((r) => sf.text.slice(r.pos, r.end)).join("\n")
}

/** Type guard matching function declarations, expressions, arrows, and methods. */
export const isFunctionNode = (ts: TsModule, node: import("typescript").Node): node is import("typescript").FunctionLikeDeclarationBase =>
  ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)

/** Derive a stable display name for a function-like AST node. */
export const resolveFnName = (ts: TsModule, node: import("typescript").FunctionLikeDeclarationBase): string => {
  if (ts.isFunctionDeclaration(node) && node.name !== undefined) return node.name.text
  if (ts.isMethodDeclaration(node) && ts.isIdentifier(node.name)) return node.name.text
  if ((ts.isArrowFunction(node) || ts.isFunctionExpression(node)) && ts.isVariableDeclaration(node.parent) && ts.isIdentifier(node.parent.name)) {
    return node.parent.name.text
  }
  return "<anonymous>"
}

/** Return true when a node sits inside a pre-submit input/change event handler. */
export const isInPreSubmitHandler = (ts: TsModule, node: import("typescript").Node): boolean => {
  let cur: import("typescript").Node | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isJsxAttribute(cur) && isPreSubmitAttr(cur.name.getText())) return true
    if (ts.isMethodDeclaration(cur) && ts.isIdentifier(cur.name) && /^handle(Input|Change)/.test(cur.name.text)) return true
    if (ts.isVariableDeclaration(cur) && ts.isIdentifier(cur.name) && /^handle(Input|Change)/.test(cur.name.text)) return true
    if (ts.isFunctionDeclaration(cur) && cur.name !== undefined && /^handle(Input|Change)/.test(cur.name.text)) return true
    cur = cur.parent
  }
  return false
}

export interface BoundParam {
  readonly localName: string
  readonly sourceName: string
  readonly paramIndex: number
  readonly node: import("typescript").Node
}

export interface FileImports {
  readonly named: Map<string, { readonly targetFile: string; readonly exportedName: string }>
  readonly namespaces: Map<string, string>
}

export const normalizeModulePath = (p: string): string => p.replace(/\\/g, "/").replace(/^\.\//, "")

export const resolveImportedPath = (fromFile: string, spec: string, knownPaths: ReadonlySet<string>): string | undefined => {
  if (!spec.startsWith(".")) return undefined
  const parts = normalizeModulePath(fromFile).split("/")
  parts.pop()
  for (const seg of spec.split("/")) {
    if (seg === "." || seg.length === 0) continue
    if (seg === "..") parts.pop()
    else parts.push(seg)
  }
  const base = parts.join("/")
  const stripped = base.replace(/\.(?:js|jsx|mjs|cjs)$/, "")
  const candidates = [base, stripped, `${stripped}.ts`, `${stripped}.tsx`, `${stripped}/index.ts`, `${stripped}/index.tsx`]
  for (const c of candidates) {
    if (knownPaths.has(c)) return c
  }
  return undefined
}

export const collectBindingNames = (ts: TsModule, name: import("typescript").BindingName, paramIndex: number, out: BoundParam[]): void => {
  if (ts.isIdentifier(name)) {
    out.push({ localName: name.text, sourceName: name.text, paramIndex, node: name })
    return
  }
  if (ts.isObjectBindingPattern(name)) {
    for (const el of name.elements) {
      const propName = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : ts.isIdentifier(el.name) ? el.name.text : ""
      if (ts.isIdentifier(el.name)) {
        out.push({ localName: el.name.text, sourceName: propName || el.name.text, paramIndex, node: el })
      } else {
        collectBindingNames(ts, el.name, paramIndex, out)
      }
    }
    return
  }
  if (ts.isArrayBindingPattern(name)) {
    for (const el of name.elements) {
      if (ts.isBindingElement(el)) collectBindingNames(ts, el.name, paramIndex, out)
    }
  }
}
