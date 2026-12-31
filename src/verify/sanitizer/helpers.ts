// lemmascript-exempt(io-adapter): HTML sanitization lattice, scope, AST callee, and CSP directive helpers for P24a/b dominance checks.

export type TsModule = typeof import("typescript")

export type HtmlState = "clean" | "sanitized" | "sanitized-mutated" | "tainted"

const HTML_STATE_RANK: Readonly<Record<HtmlState, number>> = {
  clean: 0,
  sanitized: 1,
  "sanitized-mutated": 2,
  tainted: 3,
}

export const joinHtmlState = (a: HtmlState, b: HtmlState): HtmlState => (HTML_STATE_RANK[a] >= HTML_STATE_RANK[b] ? a : b)

export interface HtmlScope {
  readonly vars: Map<string, HtmlState>
  readonly parent?: HtmlScope
}

export const makeScope = (parent?: HtmlScope): HtmlScope => (parent !== undefined ? { vars: new Map(), parent } : { vars: new Map() })

export const lookupEnv = (scope: HtmlScope, name: string): HtmlState | undefined => {
  let cur: HtmlScope | undefined = scope
  while (cur !== undefined) {
    const val = cur.vars.get(name)
    if (val !== undefined) return val
    cur = cur.parent
  }
  return undefined
}

export const assignEnv = (scope: HtmlScope, name: string, val: HtmlState, conditional: boolean): void => {
  let cur: HtmlScope | undefined = scope
  while (cur !== undefined) {
    if (cur.vars.has(name)) {
      const prev = cur.vars.get(name)!
      cur.vars.set(name, conditional ? joinHtmlState(prev, val) : val)
      return
    }
    cur = cur.parent
  }
  scope.vars.set(name, val)
}

export const DEFAULT_SANITIZERS = new Set(["DOMPurify.sanitize", "dompurify.sanitize", "sanitizeHtml", "xss", "sanitizeUrl"])

export const lineOf = (sf: import("typescript").SourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

export const calleeText = (ts: TsModule, expr: import("typescript").Expression): string => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) return `${calleeText(ts, expr.expression)}.${expr.name.text}`
  return ""
}

export const isCreateDomPurifyCall = (ts: TsModule, expr: import("typescript").Expression): boolean =>
  ts.isCallExpression(expr) && (calleeText(ts, expr.expression) === "createDOMPurify" || calleeText(ts, expr.expression) === "dompurify")

export const isConstantSafeString = (ts: TsModule, expr: import("typescript").Expression): boolean => ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)

export const parseCspDirective = (csp: string, name: string): string | undefined => {
  for (const part of csp.split(";")) {
    const trimmed = part.trim()
    if (trimmed.length === 0) continue
    const space = trimmed.search(/\s/)
    const key = (space === -1 ? trimmed : trimmed.slice(0, space)).toLowerCase()
    if (key === name.toLowerCase()) {
      return space === -1 ? "" : trimmed.slice(space).trim()
    }
  }
  return undefined
}

export const isIdentityCallback = (ts: TsModule, fn: import("typescript").Expression): boolean => {
  if (!ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) return false
  const param = fn.parameters[0]
  if (param === undefined || !ts.isIdentifier(param.name)) return false
  const pname = param.name.text

  const returnsParam = (expr: import("typescript").Expression): boolean => {
    if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
      return returnsParam(expr.expression)
    }
    if (ts.isIdentifier(expr)) return expr.text === pname
    if (ts.isCallExpression(expr)) {
      const cname = calleeText(ts, expr.expression)
      if ((cname === "String" || cname === `${pname}.trim` || cname === `${pname}.toString`) && (expr.arguments.length === 0 || expr.arguments[0]?.getText() === pname)) {
        return true
      }
    }
    if (ts.isTemplateExpression(expr)) {
      return expr.templateSpans.some((s) => returnsParam(s.expression))
    }
    return false
  }

  if (ts.isBlock(fn.body)) {
    for (const stmt of fn.body.statements) {
      if (ts.isReturnStatement(stmt) && stmt.expression !== undefined && returnsParam(stmt.expression)) return true
    }
    return false
  }
  return returnsParam(fn.body)
}
