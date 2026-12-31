// lemmascript-exempt(io-adapter): P24a/b inter-procedural sanitizer dominance, single-parse anti-mXSS, Trusted Types policy non-identity, and CSP alignment checker.
import { verifySanitizer, type SanitizerReport, type SanitizerSpec } from "../../check/sanitizer/index"
import type { ProofLevel } from "../../receipt"

export interface SanitizerSourceInput {
  readonly path: string
  readonly code: string
}

export interface SanitizerVerifyOptions {
  /** Custom sanitizer/escaper specs verified via P24a `verifySanitizer`. */
  readonly customSanitizers?: readonly SanitizerSpec[]
  /** Extra function names trusted as safe HTML sanitizers (beyond DOMPurify.sanitize / sanitizeHtml). */
  readonly trustedSanitizers?: readonly string[]
  /** HTTP Content-Security-Policy header string(s) for Trusted Types alignment checks. */
  readonly cspHeaders?: readonly string[]
}

export type SanitizerDomFindingCode =
  | "unsanitized-html-sink"
  | "post-sanitize-concat"
  | "post-sanitize-mutation"
  | "passthrough-trusted-types-policy"
  | "missing-require-trusted-types"
  | "csp-trusted-types-mismatch"
  | "csp-trusted-types-wildcard"
  | "custom-sanitizer-unsafe"

export interface SanitizerDomFinding {
  readonly code: SanitizerDomFindingCode
  readonly severity: "error" | "warn"
  readonly location: string
  readonly message: string
}

export interface SanitizerVerifyReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SanitizerDomFinding[]
  readonly customSanitizerReports: readonly SanitizerReport[]
  readonly createdPolicies: readonly string[]
}

type TsModule = typeof import("typescript")

type HtmlState = "clean" | "sanitized" | "sanitized-mutated" | "tainted"

const HTML_STATE_RANK: Readonly<Record<HtmlState, number>> = {
  clean: 0,
  sanitized: 1,
  "sanitized-mutated": 2,
  tainted: 3,
}

const joinHtmlState = (a: HtmlState, b: HtmlState): HtmlState => (HTML_STATE_RANK[a] >= HTML_STATE_RANK[b] ? a : b)

interface HtmlScope {
  readonly vars: Map<string, HtmlState>
  readonly parent?: HtmlScope
}

const makeScope = (parent?: HtmlScope): HtmlScope => (parent !== undefined ? { vars: new Map(), parent } : { vars: new Map() })

const lookupEnv = (scope: HtmlScope, name: string): HtmlState | undefined => {
  let cur: HtmlScope | undefined = scope
  while (cur !== undefined) {
    const val = cur.vars.get(name)
    if (val !== undefined) return val
    cur = cur.parent
  }
  return undefined
}

const assignEnv = (scope: HtmlScope, name: string, val: HtmlState, conditional: boolean): void => {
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

const DEFAULT_SANITIZERS = new Set(["DOMPurify.sanitize", "dompurify.sanitize", "sanitizeHtml", "sanitize"])

const lineOf = (sf: import("typescript").SourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

const calleeText = (ts: TsModule, expr: import("typescript").Expression): string => {
  if (ts.isIdentifier(expr)) return expr.text
  if (ts.isPropertyAccessExpression(expr)) return `${calleeText(ts, expr.expression)}.${expr.name.text}`
  return ""
}

const isConstantSafeString = (ts: TsModule, expr: import("typescript").Expression): boolean => ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)

const parseCspDirective = (csp: string, name: string): string | undefined => {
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

const isIdentityCallback = (ts: TsModule, fn: import("typescript").Expression): boolean => {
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

/**
 * Verify P24a/b inter-procedural HTML sanitizer dominance, single-parse anti-mXSS
 * (catching post-sanitization concatenation or decode/replace mutations), Trusted Types
 * policy non-identity, CSP alignment, and custom sanitizer specs via `verifySanitizer`.
 */
export const verifySanitizerDominance = async (sources: readonly SanitizerSourceInput[], options: SanitizerVerifyOptions = {}): Promise<SanitizerVerifyReport> => {
  const ts = await import("typescript")
  const findings: SanitizerDomFinding[] = []
  const customSanitizerReports: SanitizerReport[] = []
  const createdPolicies: string[] = []
  const trustedSanitizers = new Set(DEFAULT_SANITIZERS)

  for (const name of options.trustedSanitizers ?? []) trustedSanitizers.add(name)

  // 1. Run Wave 2 verifySanitizer on declared custom sanitizers
  for (const spec of options.customSanitizers ?? []) {
    const rep = verifySanitizer(spec)
    customSanitizerReports.push(rep)
    if (rep.ok) {
      trustedSanitizers.add(spec.name)
    } else {
      for (const f of rep.findings) {
        findings.push({
          code: "custom-sanitizer-unsafe",
          severity: "error",
          location: `sanitizer:${spec.name}`,
          message: f.message,
        })
      }
    }
  }

  // 2. Collect cross-file function return HTML-state summaries
  const sourceFiles = sources.map((s) => ({
    path: s.path,
    sf: ts.createSourceFile(s.path, s.code, ts.ScriptTarget.Latest, true, s.path.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS),
  }))

  const fnState = new Map<string, HtmlState>()

  const isSanitizerCall = (name: string): boolean => {
    if (trustedSanitizers.has(name)) return true
    const short = name.split(".").pop() ?? name
    return trustedSanitizers.has(short)
  }

  const evalHtmlState = (sf: import("typescript").SourceFile, expr: import("typescript").Expression, env: HtmlScope): HtmlState => {
    if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
      return evalHtmlState(sf, expr.expression, env)
    }
    if (isConstantSafeString(ts, expr)) return "clean"
    if (ts.isIdentifier(expr)) return lookupEnv(env, expr.text) ?? "tainted"
    if (ts.isCallExpression(expr)) {
      const name = calleeText(ts, expr.expression)
      if (isSanitizerCall(name)) return "sanitized"
      if (ts.isPropertyAccessExpression(expr.expression)) {
        const method = expr.expression.name.text
        if (method === "replace" || method === "replaceAll" || method === "concat" || method === "slice") {
          const recv = evalHtmlState(sf, expr.expression.expression, env)
          if (recv === "sanitized" || recv === "sanitized-mutated") return "sanitized-mutated"
        }
        if (name === "decodeURIComponent" || name === "decodeURI") {
          const a0 = expr.arguments[0]
          if (a0 !== undefined) {
            const st = evalHtmlState(sf, a0, env)
            if (st === "sanitized" || st === "sanitized-mutated") return "sanitized-mutated"
          }
        }
        // policy.createHTML(...)
        if (method === "createHTML" && expr.arguments[0] !== undefined) {
          return lookupEnv(env, `${expr.expression.expression.getText(sf)}.createHTML`) ?? "tainted"
        }
      }
      const short = name.split(".").pop() ?? name
      const ret = fnState.get(short)
      if (ret !== undefined) return ret
      return "tainted"
    }
    if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.PlusToken) {
      const l = evalHtmlState(sf, expr.left, env)
      const r = evalHtmlState(sf, expr.right, env)
      if (l === "sanitized" || r === "sanitized" || l === "sanitized-mutated" || r === "sanitized-mutated") {
        return "sanitized-mutated"
      }
      if (l === "clean" && r === "clean") return "clean"
      return "tainted"
    }
    if (ts.isTemplateExpression(expr)) {
      let sawSanitized = false
      let sawTainted = false
      for (const span of expr.templateSpans) {
        const st = evalHtmlState(sf, span.expression, env)
        if (st === "sanitized" || st === "sanitized-mutated") sawSanitized = true
        else if (st === "tainted") sawTainted = true
      }
      if (sawSanitized) return "sanitized-mutated"
      return sawTainted ? "tainted" : "clean"
    }
    return "tainted"
  }

  const checkSinkExpr = (path: string, sf: import("typescript").SourceFile, sinkName: string, expr: import("typescript").Expression, env: HtmlScope): void => {
    const state = evalHtmlState(sf, expr, env)
    const loc = `${path}:${lineOf(sf, expr.getStart(sf))}`
    if (state === "sanitized-mutated") {
      findings.push({
        code: "post-sanitize-concat",
        severity: "error",
        location: loc,
        message: `HTML written to "${sinkName}" was concatenated or mutated after sanitization, breaking single-parse anti-mXSS safety.`,
      })
    } else if (state === "tainted") {
      findings.push({
        code: "unsanitized-html-sink",
        severity: "error",
        location: loc,
        message: `HTML sink "${sinkName}" is not dominated by a verified sanitizer.`,
      })
    }
  }

  const isFnNode = (n: import("typescript").Node): n is import("typescript").FunctionLikeDeclarationBase =>
    ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isMethodDeclaration(n)

  const bindFnParams = (fn: import("typescript").FunctionLikeDeclarationBase, scope: HtmlScope): void => {
    for (const p of fn.parameters) {
      if (ts.isIdentifier(p.name)) scope.vars.set(p.name.text, "tainted")
    }
  }

  const isBranchStmt = (n: import("typescript").Node): boolean =>
    ts.isSwitchStatement(n) || ts.isForStatement(n) || ts.isForInStatement(n) || ts.isForOfStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n) || ts.isTryStatement(n)

  const handleAssign = (sf: import("typescript").SourceFile, node: import("typescript").BinaryExpression, env: HtmlScope, inBranch: boolean): void => {
    if (!ts.isIdentifier(node.left)) return
    const op = node.operatorToken.kind
    if (op === ts.SyntaxKind.EqualsToken) {
      assignEnv(env, node.left.text, evalHtmlState(sf, node.right, env), inBranch)
    } else if (op === ts.SyntaxKind.PlusEqualsToken) {
      const prev = lookupEnv(env, node.left.text) ?? "tainted"
      const rhs = evalHtmlState(sf, node.right, env)
      const mut = prev === "sanitized" || rhs === "sanitized" || prev === "sanitized-mutated" || rhs === "sanitized-mutated"
      assignEnv(env, node.left.text, mut ? "sanitized-mutated" : prev === "clean" && rhs === "clean" ? "clean" : "tainted", inBranch)
    }
  }

  // Pass 1: propagate return HTML states across helper functions with lexical scoping & lattice join
  for (let iter = 0; iter < 4; iter += 1) {
    for (const { sf } of sourceFiles) {
      const scanFn = (node: import("typescript").Node): void => {
        if (
          (ts.isFunctionDeclaration(node) && node.name !== undefined && node.body !== undefined) ||
          (ts.isVariableDeclaration(node) &&
            ts.isIdentifier(node.name) &&
            node.initializer !== undefined &&
            (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)))
        ) {
          const fname = ts.isFunctionDeclaration(node) ? (node.name?.text ?? "") : node.name.getText(sf)
          const fnNode = ts.isFunctionDeclaration(node) ? node : (node.initializer as import("typescript").ArrowFunction | import("typescript").FunctionExpression)
          const fnBody = fnNode.body
          if (fname.length > 0 && fnBody !== undefined) {
            const rootScope = makeScope()
            bindFnParams(fnNode, rootScope)
            let retState: HtmlState | undefined
            const collectBody = (n: import("typescript").Node, scope: HtmlScope, inBranch: boolean): void => {
              if (n !== fnBody && isFnNode(n)) return
              if (ts.isBlock(n) && n !== fnBody) {
                const childScope = makeScope(scope)
                for (const stmt of n.statements) collectBody(stmt, childScope, inBranch)
                return
              }
              if (ts.isIfStatement(n)) {
                collectBody(n.expression, scope, inBranch)
                collectBody(n.thenStatement, makeScope(scope), true)
                if (n.elseStatement !== undefined) collectBody(n.elseStatement, makeScope(scope), true)
                return
              }
              if (isBranchStmt(n)) {
                ts.forEachChild(n, (c) => collectBody(c, makeScope(scope), true))
                return
              }
              if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
                scope.vars.set(n.name.text, evalHtmlState(sf, n.initializer, scope))
              } else if (ts.isBinaryExpression(n)) handleAssign(sf, n, scope, inBranch)
              else if (ts.isReturnStatement(n) && n.expression !== undefined) {
                const st = evalHtmlState(sf, n.expression, scope)
                retState = retState === undefined ? st : joinHtmlState(retState, st)
              }
              ts.forEachChild(n, (c) => collectBody(c, scope, inBranch))
            }
            if (ts.isBlock(fnBody)) collectBody(fnBody, rootScope, false)
            else retState = evalHtmlState(sf, fnBody, rootScope)
            if (retState !== undefined) {
              const prev = fnState.get(fname)
              fnState.set(fname, prev === undefined ? retState : joinHtmlState(prev, retState))
            }
          }
        }
        ts.forEachChild(node, scanFn)
      }
      scanFn(sf)
    }
  }

  // Pass 2: check sinks & Trusted Types policies with lexical function/block scoping
  for (const { path, sf } of sourceFiles) {
    const visit = (node: import("typescript").Node, env: HtmlScope, inBranch: boolean): void => {
      if (isFnNode(node)) {
        const fnScope = makeScope(env)
        bindFnParams(node, fnScope)
        if (node.body !== undefined) visit(node.body, fnScope, false)
        return
      }
      if (ts.isBlock(node)) {
        const blockScope = makeScope(env)
        for (const stmt of node.statements) visit(stmt, blockScope, inBranch)
        return
      }
      if (ts.isIfStatement(node)) {
        visit(node.expression, env, inBranch)
        visit(node.thenStatement, makeScope(env), true)
        if (node.elseStatement !== undefined) visit(node.elseStatement, makeScope(env), true)
        return
      }
      if (isBranchStmt(node)) {
        ts.forEachChild(node, (c) => visit(c, makeScope(env), true))
        return
      }
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        env.vars.set(node.name.text, evalHtmlState(sf, node.initializer, env))
      }
      if (ts.isBinaryExpression(node)) handleAssign(sf, node, env, inBranch)

      // Trusted Types createPolicy check
      if (ts.isCallExpression(node)) {
        const cname = calleeText(ts, node.expression)
        if (cname === "trustedTypes.createPolicy" || cname === "window.trustedTypes.createPolicy") {
          const pNameArg = node.arguments[0]
          const pConfig = node.arguments[1]
          const policyName = pNameArg !== undefined && ts.isStringLiteral(pNameArg) ? pNameArg.text : "<dynamic>"
          createdPolicies.push(policyName)
          if (pConfig !== undefined && ts.isObjectLiteralExpression(pConfig)) {
            for (const prop of pConfig.properties) {
              if (ts.isPropertyAssignment(prop)) {
                const hookName = prop.name.getText(sf).replace(/['"]/g, "")
                if (hookName === "createHTML" || hookName === "createScript" || hookName === "createScriptURL") {
                  if (isIdentityCallback(ts, prop.initializer)) {
                    findings.push({
                      code: "passthrough-trusted-types-policy",
                      severity: "error",
                      location: `${path}:${lineOf(sf, prop.getStart(sf))}`,
                      message: `Trusted Types policy "${policyName}" defines a pass-through/identity ${hookName} hook.`,
                    })
                  }
                }
              }
            }
          }
        }

        // DOM HTML call sinks
        if (ts.isPropertyAccessExpression(node.expression)) {
          const method = node.expression.name.text
          if (method === "insertAdjacentHTML" && node.arguments[1] !== undefined) {
            checkSinkExpr(path, sf, "insertAdjacentHTML", node.arguments[1], env)
          } else if ((method === "write" || method === "writeln") && node.expression.expression.getText(sf).endsWith("document") && node.arguments[0] !== undefined) {
            checkSinkExpr(path, sf, `document.${method}`, node.arguments[0], env)
          } else if (method === "createContextualFragment" && node.arguments[0] !== undefined) {
            checkSinkExpr(path, sf, "createContextualFragment", node.arguments[0], env)
          } else if (method === "parseFromString" && node.arguments[0] !== undefined && node.arguments[1] !== undefined && node.arguments[1].getText(sf).includes("text/html")) {
            checkSinkExpr(path, sf, "DOMParser.parseFromString", node.arguments[0], env)
          }
        }
      }

      // innerHTML / outerHTML assignment sinks
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(node.left)) {
        const prop = node.left.name.text
        if (prop === "innerHTML" || prop === "outerHTML") {
          checkSinkExpr(path, sf, prop, node.right, env)
        }
      }

      // JSX dangerouslySetInnerHTML={{ __html: expr }}
      if (
        ts.isJsxAttribute(node) &&
        node.name.getText(sf) === "dangerouslySetInnerHTML" &&
        node.initializer !== undefined &&
        ts.isJsxExpression(node.initializer) &&
        node.initializer.expression !== undefined
      ) {
        if (ts.isObjectLiteralExpression(node.initializer.expression)) {
          for (const prop of node.initializer.expression.properties) {
            if (ts.isPropertyAssignment(prop) && prop.name.getText(sf).replace(/['"]/g, "") === "__html") {
              checkSinkExpr(path, sf, "dangerouslySetInnerHTML", prop.initializer, env)
            }
          }
        }
      }

      ts.forEachChild(node, (child) => visit(child, env, inBranch))
    }
    visit(sf, makeScope(), false)
  }

  // 3. CSP Trusted Types alignment check
  if (options.cspHeaders !== undefined && options.cspHeaders.length > 0) {
    let hasRequire = false
    const allowedPolicies = new Set<string>()
    for (const csp of options.cspHeaders) {
      const req = parseCspDirective(csp, "require-trusted-types-for")
      if (req !== undefined && req.toLowerCase().includes("'script'")) hasRequire = true
      const tt = parseCspDirective(csp, "trusted-types")
      if (tt !== undefined) {
        for (const tok of tt.split(/\s+/).filter((t) => t.length > 0)) {
          if (tok === "*") {
            findings.push({
              code: "csp-trusted-types-wildcard",
              severity: "error",
              location: "csp:trusted-types",
              message: "CSP trusted-types directive uses wildcard '*', defeating policy allowlisting.",
            })
          }
          allowedPolicies.add(tok)
        }
      }
    }
    if (!hasRequire) {
      findings.push({
        code: "missing-require-trusted-types",
        severity: "error",
        location: "csp:require-trusted-types-for",
        message: "CSP header omits `require-trusted-types-for 'script'`.",
      })
    }
    for (const p of createdPolicies) {
      if (p !== "<dynamic>" && allowedPolicies.size > 0 && !allowedPolicies.has(p) && !allowedPolicies.has("*")) {
        findings.push({
          code: "csp-trusted-types-mismatch",
          severity: "error",
          location: `csp:trusted-types:${p}`,
          message: `Created Trusted Types policy "${p}" is not listed in CSP trusted-types directive.`,
        })
      }
    }
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "static-ir-proved",
    findings,
    customSanitizerReports,
    createdPolicies,
  }
}
