import { getOrCreateDataflowProgram } from "../ts-dataflow/program"
import { returnSummaries } from "./returns"
// P24a/b inter-procedural sanitizer dominance, single-parse anti-mXSS, Trusted Types policy non-identity, and CSP alignment checker.
import type { SanitizerReport, SanitizerSpec } from "../../check/sanitizer/index"
import type { ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import { checkCspTrustedTypes, verifyCustomSanitizers } from "./csp"
import {
  DEFAULT_SANITIZERS,
  assignEnv,
  calleeText,
  isConstantSafeString,
  isCreateDomPurifyCall,
  isIdentityCallback,
  joinHtmlState,
  lineOf,
  lookupEnv,
  makeScope,
  type HtmlScope,
  type HtmlState,
} from "./helpers"

export interface SanitizerSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

export interface SanitizerVerifyOptions {
  /** Custom sanitizer/escaper specs verified via P24a `verifySanitizer`. */
  readonly customSanitizers?: readonly SanitizerSpec[]
  /** Extra function names trusted as safe HTML sanitizers (beyond DOMPurify.sanitize / sanitizeHtml). */
  readonly trustedSanitizers?: readonly string[]
  /** HTTP Content-Security-Policy header string(s) for Trusted Types alignment checks. */
  readonly cspHeaders?: readonly string[]
  readonly astCache?: SharedAstCache
}

export type SanitizerDomFindingCode =
  | "unresolved-return"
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
  readonly severity: "error" | "warn" | "inconclusive"
  readonly location: string
  readonly message: string
}

export interface SanitizerVerifyReport {
  readonly obligations: number
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SanitizerDomFinding[]
  readonly customSanitizerReports: readonly SanitizerReport[]
  readonly createdPolicies: readonly string[]
}

/**
 * Verify P24a/b inter-procedural HTML sanitizer dominance, single-parse anti-mXSS
 * (catching post-sanitization concatenation or decode/replace mutations), Trusted Types
 * policy non-identity, CSP alignment, and custom sanitizer specs via `verifySanitizer`.
 */
export const verifySanitizerDominance = async (sources: readonly SanitizerSourceInput[], options: SanitizerVerifyOptions = {}): Promise<SanitizerVerifyReport> => {
  const ts = await loadTypeScript()
  const findings: SanitizerDomFinding[] = []
  const customSanitizerReports: SanitizerReport[] = []
  const createdPolicies: string[] = []
  if (ts === undefined) {
    return { ok: false, proofLevel: "unverified", obligations: 0, findings, customSanitizerReports, createdPolicies }
  }
  const trustedSanitizers = new Set(DEFAULT_SANITIZERS)

  for (const name of options.trustedSanitizers ?? []) trustedSanitizers.add(name)

  // 1. Run Wave 2 verifySanitizer on declared custom sanitizers
  findings.push(...verifyCustomSanitizers(options.customSanitizers ?? [], trustedSanitizers, customSanitizerReports))

  // 2. Collect cross-file function return HTML-state summaries
  let obligations = 0
  const program = getOrCreateDataflowProgram(ts, sources)
  const sourceFiles = sources.map((s) => ({
    path: s.path,
    sf: program.getSourceFile(s.path) ?? s.sourceFile ?? getCachedAst(ts, options.astCache, s.path, s.code),
  }))

  const summaries = returnSummaries(program)

  const isSanitizerCall = (expr: import("typescript").Expression, name: string): boolean =>
    trustedSanitizers.has(name) || (ts.isPropertyAccessExpression(expr) && expr.name.text === "sanitize" && isCreateDomPurifyCall(ts, expr.expression))

  const evalHtmlState = (sf: import("typescript").SourceFile, expr: import("typescript").Expression, env: HtmlScope): HtmlState => {
    if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr)) {
      return evalHtmlState(sf, expr.expression, env)
    }
    if (isConstantSafeString(ts, expr)) return "clean"
    if (ts.isIdentifier(expr)) return lookupEnv(env, expr.text) ?? "tainted"
    if (ts.isConditionalExpression(expr)) {
      const known = program.isKnownConstantBool(expr.condition)
      if (known !== undefined) return evalHtmlState(sf, known ? expr.whenTrue : expr.whenFalse, env)
      return joinHtmlState(evalHtmlState(sf, expr.whenTrue, env), evalHtmlState(sf, expr.whenFalse, env))
    }
    if (ts.isCallExpression(expr)) {
      const summary = summaries.read(expr)
      if (summary !== undefined) return summary
      const name = calleeText(ts, expr.expression)
      if (isSanitizerCall(expr.expression, name)) return "sanitized"
      if (
        name === "decodeURIComponent" ||
        name === "decodeURI" ||
        name === "window.decodeURIComponent" ||
        name === "window.decodeURI" ||
        name === "globalThis.decodeURIComponent" ||
        name === "globalThis.decodeURI" ||
        name === "self.decodeURIComponent" ||
        name === "self.decodeURI"
      ) {
        const a0 = expr.arguments[0]
        if (a0 !== undefined) {
          const st = evalHtmlState(sf, a0, env)
          if (st === "sanitized" || st === "sanitized-mutated") return "sanitized-mutated"
        }
      }
      if (ts.isPropertyAccessExpression(expr.expression)) {
        const method = expr.expression.name.text
        if (method === "replace" || method === "replaceAll" || method === "concat" || method === "slice") {
          const recv = evalHtmlState(sf, expr.expression.expression, env)
          if (recv === "sanitized" || recv === "sanitized-mutated") return "sanitized-mutated"
        }
        // policy.createHTML(...)
        if (method === "createHTML" && expr.arguments[0] !== undefined) {
          return lookupEnv(env, `${expr.expression.expression.getText(sf)}.createHTML`) ?? "tainted"
        }
      }
      return "tainted"
    }
    if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.PlusToken) {
      const l = evalHtmlState(sf, expr.left, env)
      const r = evalHtmlState(sf, expr.right, env)
      if (l === "pending" || r === "pending") return "pending"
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
        if (st === "pending") return st
        if (st === "sanitized" || st === "sanitized-mutated") sawSanitized = true
        else if (st === "tainted") sawTainted = true
      }
      if (sawSanitized) return "sanitized-mutated"
      return sawTainted ? "tainted" : "clean"
    }
    return "tainted"
  }

  const checkSinkExpr = (path: string, sf: import("typescript").SourceFile, sinkName: string, expr: import("typescript").Expression, env: HtmlScope): void => {
    obligations++
    const state = evalHtmlState(sf, expr, env)
    const loc = `${path}:${lineOf(sf, expr.getStart(sf))}`
    if (state === "pending") {
      findings.push({ code: "unresolved-return", severity: "inconclusive", location: loc, message: "No reachable return value for this HTML expression could be established." })
    } else if (state === "sanitized-mutated") {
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

  const isLogicalOp = (kind: import("typescript").SyntaxKind): boolean =>
    kind === ts.SyntaxKind.AmpersandAmpersandToken || kind === ts.SyntaxKind.BarBarToken || kind === ts.SyntaxKind.QuestionQuestionToken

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
        if (fname.length > 0 && fnBody !== undefined)
          summaries.register(fnNode, () => {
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
              if (ts.isConditionalExpression(n)) {
                collectBody(n.condition, scope, inBranch)
                collectBody(n.whenTrue, scope, true)
                collectBody(n.whenFalse, scope, true)
                return
              }
              if (ts.isBinaryExpression(n) && isLogicalOp(n.operatorToken.kind)) {
                collectBody(n.left, scope, inBranch)
                collectBody(n.right, scope, true)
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
            return retState
          })
      }
      ts.forEachChild(node, scanFn)
    }
    scanFn(sf)
  }
  summaries.solve()

  // Pass 2: check sinks & Trusted Types policies with lexical function/block scoping
  for (const { path, sf } of sourceFiles) {
    const isTextReadChain = (node: import("typescript").Node): boolean => {
      let cur: import("typescript").Node = node
      while (ts.isPropertyAccessExpression(cur.parent) || ts.isNonNullExpression(cur.parent) || ts.isParenthesizedExpression(cur.parent)) {
        if (ts.isPropertyAccessExpression(cur.parent) && (cur.parent.name.text === "textContent" || cur.parent.name.text === "innerText")) return true
        cur = cur.parent
      }
      return false
    }
    const isDetachedDomParser = (call: import("typescript").CallExpression): boolean => {
      if (isTextReadChain(call)) return true
      const p = call.parent
      if (!ts.isVariableDeclaration(p) || !ts.isIdentifier(p.name)) return false
      let scope: import("typescript").Node | undefined = p.parent
      while (scope !== undefined && !ts.isBlock(scope) && !ts.isSourceFile(scope)) scope = scope.parent
      if (scope === undefined) return false
      let refs = 0
      let safe = true
      const scan = (n: import("typescript").Node): void => {
        if (!safe || n === p.name) return
        if (ts.isIdentifier(n) && n.text === (p.name as import("typescript").Identifier).text) {
          if ((ts.isPropertyAccessExpression(n.parent) || ts.isPropertyAssignment(n.parent)) && n.parent.name === n) return
          refs += 1
          if (!isTextReadChain(n)) safe = false
          return
        }
        ts.forEachChild(n, scan)
      }
      scan(scope)
      return refs > 0 && safe
    }
    const isSafeStaticAttr = (attr: import("typescript").JsxAttribute, val: import("typescript").Expression, env: HtmlScope): boolean => {
      const elem = attr.parent.parent
      if (!(ts.isJsxOpeningElement(elem) || ts.isJsxSelfClosingElement(elem))) return false
      const tag = elem.tagName.getText(sf)
      if (
        tag === "script" &&
        attr.parent.properties.some((p) => ts.isJsxAttribute(p) && p.name.getText(sf) === "type" && (p.initializer?.getText(sf).includes("application/ld+json") ?? false))
      )
        return true
      return (tag === "style" || tag === "script") && evalHtmlState(sf, val, env) === "clean"
    }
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
      if (ts.isConditionalExpression(node)) {
        visit(node.condition, env, inBranch)
        visit(node.whenTrue, env, true)
        visit(node.whenFalse, env, true)
        return
      }
      if (ts.isBinaryExpression(node) && isLogicalOp(node.operatorToken.kind)) {
        visit(node.left, env, inBranch)
        visit(node.right, env, true)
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
          } else if (
            method === "parseFromString" &&
            node.arguments[0] !== undefined &&
            node.arguments[1] !== undefined &&
            node.arguments[1].getText(sf).includes("text/html") &&
            !isDetachedDomParser(node)
          ) {
            checkSinkExpr(path, sf, "DOMParser.parseFromString", node.arguments[0], env)
          }
        }
      }

      // innerHTML / outerHTML assignment sinks (including += append)
      if (
        ts.isBinaryExpression(node) &&
        (node.operatorToken.kind === ts.SyntaxKind.EqualsToken || node.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) &&
        ts.isPropertyAccessExpression(node.left)
      ) {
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
              if (!isSafeStaticAttr(node, prop.initializer, env)) checkSinkExpr(path, sf, "dangerouslySetInnerHTML", prop.initializer, env)
            }
          }
        }
      }

      ts.forEachChild(node, (child) => visit(child, env, inBranch))
    }
    const rootScope = makeScope()
    // Pre-collect module-level const clean strings so hoisted references (e.g. Expo Router +html.tsx <style>) resolve.
    for (let pass = 0; pass < 2; pass += 1) {
      for (const stmt of sf.statements) {
        if (!ts.isVariableStatement(stmt) || (stmt.declarationList.flags & ts.NodeFlags.Const) === 0) continue
        for (const decl of stmt.declarationList.declarations) {
          if (ts.isIdentifier(decl.name) && decl.initializer !== undefined && evalHtmlState(sf, decl.initializer, rootScope) === "clean") {
            rootScope.vars.set(decl.name.text, "clean")
          }
        }
      }
    }
    visit(sf, rootScope, false)
  }

  // 3. CSP Trusted Types alignment check
  if (options.cspHeaders !== undefined && options.cspHeaders.length > 0) {
    findings.push(...checkCspTrustedTypes(options.cspHeaders, createdPolicies))
  }

  return {
    obligations,
    ok: findings.every((f) => f.severity === "warn"),
    proofLevel: "static-ir-proved",
    findings,
    customSanitizerReports,
    createdPolicies,
  }
}
