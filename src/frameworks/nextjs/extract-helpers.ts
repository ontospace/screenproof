// Shared types, constants, AST helpers, and CFG classifiers/simulators for Next.js obligation extraction.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { CfgBranchRole, CfgClassifier, CfgLowering, CfgStmt } from "../../verify/symbolic-cfg"

export type NextjsRuleId = "nextjs/server-action-auth" | "nextjs/cache-tenant-isolation" | "nextjs/redirect-swallowed" | "nextjs/route-handler-auth"

export const NEXTJS_RULE_IDS: readonly NextjsRuleId[] = ["nextjs/server-action-auth", "nextjs/cache-tenant-isolation", "nextjs/redirect-swallowed", "nextjs/route-handler-auth"]

export type NextjsSignalKind = "RedirectSignal" | "NotFoundSignal" | "ForbiddenSignal" | "UnauthorizedSignal"

export interface NextjsObligation {
  readonly ruleId: NextjsRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly signalKind?: NextjsSignalKind
  readonly catchMode?: "OutsideTry" | "RethrowsSignal" | "SwallowsSignal"
  readonly cfg?: CfgLowering
  readonly targetLine?: number
  readonly tenantRefs?: readonly string[]
  readonly keyedRefs?: readonly string[]
}

export type FnNode = import("typescript").FunctionLikeDeclaration
export type CallNode = import("typescript").CallExpression
export type CatchNode = import("typescript").CatchClause
export type StmtNode = import("typescript").Statement
type TaggedNode = import("typescript").TaggedTemplateExpression

export interface NextjsAuthOptions {
  readonly authFunctions?: readonly string[]
}

export const NEXTJS_CUE_RE = /["']use (?:server|cache)["']|["']next\/(?:cache|navigation|headers|server)["']/
export const ROUTE_FILE_RE = /(?:^|\/)route\.[cm]?[jt]sx?$/i
export const MUTATING_HTTP_METHODS = new Set(["POST", "PUT", "PATCH", "DELETE"])
const WRITE_METHODS = new Set(["insert", "update", "delete", "create", "upsert", "createMany", "updateMany", "deleteMany"])
const DB_ROOTS = new Set(["prisma", "db", "sql", "tx", "knex", "drizzle"])
const THROWING_AUTH_CALLEES = new Set(["requireAuth", "requireUser", "assertAuth", "protect"])
const REQ_BODY_METHODS = new Set(["json", "text", "formData", "blob", "arrayBuffer"])
const REQ_ROOTS = new Set(["req", "request", "res", "response"])
const NON_AUTH_CALLEES = new Set(["formData", "parseBody"])
const NON_AUTH_GLOBALS = new Set(["JSON", "Math", "Date", "Object", "Array", "Number", "String", "Boolean", "Buffer", "parseInt", "parseFloat", "headers", "cookies"])
export const TENANT_IDENT_RE = /^(?:tenantId|tenant_id|userId|user_id|orgId|org_id|organizationId|accountId|workspaceId|teamId|session|currentUser|user)$/
export const TENANT_FETCHERS = new Set(["auth", "getSession", "getServerSession", "currentUser", "cookies", "headers"])
const SQL_WRITE_RE = /\b(?:INSERT|UPDATE|DELETE|ALTER|DROP|TRUNCATE)\b/i
export const RETHROW_HELPERS = new Set(["unstable_rethrow", "isRedirectError", "isNotFoundError", "isForbiddenError", "isUnauthorizedError"])
const CONTROL_FLOW_SIGNALS: Readonly<Record<string, NextjsSignalKind>> = {
  redirect: "RedirectSignal",
  permanentRedirect: "RedirectSignal",
  notFound: "NotFoundSignal",
  forbidden: "ForbiddenSignal",
  unauthorized: "UnauthorizedSignal",
}

export const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isDirective = (ts: TsModule, stmt: StmtNode, value: string): boolean =>
  ts.isExpressionStatement(stmt) && ts.isStringLiteral(stmt.expression) && stmt.expression.text === value
export const hasLeadingDirective = (ts: TsModule, stmts: readonly StmtNode[], value: string): boolean => stmts.length > 0 && isDirective(ts, stmts[0]!, value)
export const hasBodyDirective = (ts: TsModule, fn: FnNode, value: string): boolean =>
  fn.body !== undefined && ts.isBlock(fn.body) && hasLeadingDirective(ts, fn.body.statements, value)
export const hasExportMod = (ts: TsModule, n: TsNode): boolean => ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false)

export const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

export const pushOb = (obs: NextjsObligation[], sf: TsSourceFile, file: string, node: TsNode, info: Omit<NextjsObligation, "file" | "line">): void => {
  obs.push({ ...info, file, line: lineOf(sf, node) })
}

const rootIdentName = (ts: TsModule, expr: TsExpression): string | undefined => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isPropertyAccessExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return ts.isIdentifier(cur) ? cur.text : undefined
}
const isWriteMember = (name: string, root: string | undefined): boolean => WRITE_METHODS.has(name) || (root !== undefined && DB_ROOTS.has(root) && name === "execute")
const isWriteCall = (ts: TsModule, call: CallNode): boolean => {
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isPropertyAccessExpression(callee)) return false
  return isWriteMember(callee.name.text, rootIdentName(ts, callee.expression))
}
const templateText = (ts: TsModule, node: TaggedNode): string => (ts.isNoSubstitutionTemplateLiteral(node.template) ? node.template.text : node.template.head.text)
const isSqlWriteTemplate = (ts: TsModule, node: TaggedNode): boolean => {
  const tag = unwrapExpr(ts, node.tag)
  return ts.isIdentifier(tag) && tag.text === "sql" && SQL_WRITE_RE.test(templateText(ts, node))
}
const isMutationNode = (ts: TsModule, n: TsNode): boolean => (ts.isCallExpression(n) && isWriteCall(ts, n)) || (ts.isTaggedTemplateExpression(n) && isSqlWriteTemplate(ts, n))

export const firstMutation = (ts: TsModule, root: TsNode): TsNode | undefined => {
  let hit: TsNode | undefined
  walkLocal(ts, root, (n) => {
    const found = hit === undefined && isMutationNode(ts, n)
    if (found) hit = n
  })
  return hit
}

export const collectLocalFns = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, FnNode> => {
  const out = new Map<string, FnNode>()
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined && n.body !== undefined) out.set(n.name.text, n)
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = unwrapExpr(ts, n.initializer)
      if (isFn(ts, init)) out.set(n.name.text, init)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const isTrivialLiteral = (ts: TsModule, expr: TsExpression): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (inner.kind === ts.SyntaxKind.NullKeyword || inner.kind === ts.SyntaxKind.FalseKeyword) return true
  if (ts.isIdentifier(inner) && inner.text === "undefined") return true
  if (ts.isVoidExpression(inner)) return true
  if (ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner)) return inner.text.length === 0
  if (ts.isNumericLiteral(inner)) return Number(inner.text) === 0
  if (ts.isObjectLiteralExpression(inner)) return inner.properties.length === 0
  return ts.isArrayLiteralExpression(inner) && inner.elements.length === 0
}

export const localFnThrows = (ts: TsModule, fn: FnNode): boolean => {
  if (fn.body === undefined) return false
  let throws = false
  walkLocal(ts, fn.body, (n) => {
    if (ts.isThrowStatement(n) || (ts.isCallExpression(n) && signalNameOf(ts, n) !== undefined)) throws = true
  })
  return throws
}

export const isLocalNoopStub = (ts: TsModule, fn: FnNode): boolean => {
  if (fn.body === undefined) return true
  if (localFnThrows(ts, fn)) return false
  if (!ts.isBlock(fn.body)) return isTrivialLiteral(ts, fn.body) || !hasMeaningfulExpr(ts, fn.body)
  if (fn.body.statements.length === 0) return true
  const returns: (TsExpression | undefined)[] = []
  walkLocal(ts, fn.body, (n) => {
    if (ts.isReturnStatement(n)) returns.push(n.expression)
  })
  if (returns.length === 0 || returns.every((r) => r === undefined || isTrivialLiteral(ts, r))) return true
  return !hasMeaningfulExpr(ts, fn.body)
}

const hasMeaningfulExpr = (ts: TsModule, root: TsNode): boolean => {
  let meaningful = false
  walkLocal(ts, root, (n) => {
    if (ts.isCallExpression(n) || ts.isAwaitExpression(n) || ts.isIfStatement(n) || ts.isConditionalExpression(n)) meaningful = true
    else if (ts.isIdentifier(n) && n.text !== "undefined") {
      const p = n.parent
      const isPropKey = (ts.isPropertyAssignment(p) && p.name === n) || (ts.isPropertyAccessExpression(p) && p.name === n)
      if (!isPropKey) meaningful = true
    }
  })
  return meaningful
}

const isExcludedBindingCall = (ts: TsModule, call: CallNode, localFns: ReadonlyMap<string, FnNode>): boolean => {
  const callee = unwrapExpr(ts, call.expression)
  const root = rootIdentName(ts, call.expression)
  if (root !== undefined && (DB_ROOTS.has(root) || NON_AUTH_GLOBALS.has(root))) return true
  if (ts.isIdentifier(callee)) {
    if (NON_AUTH_CALLEES.has(callee.text)) return true
    const local = localFns.get(callee.text)
    return local !== undefined && isLocalNoopStub(ts, local)
  }
  if (ts.isPropertyAccessExpression(callee)) {
    if (root !== undefined && REQ_ROOTS.has(root) && REQ_BODY_METHODS.has(callee.name.text)) return true
    const local = root !== undefined ? localFns.get(root) : undefined
    return local !== undefined && isLocalNoopStub(ts, local)
  }
  return false
}

const addBindingNames = (ts: TsModule, pat: import("typescript").BindingName, pos: number, out: Map<string, number>): void => {
  if (ts.isIdentifier(pat)) out.set(pat.text, pos)
  else pat.elements.forEach((el) => (ts.isBindingElement(el) ? addBindingNames(ts, el.name, pos, out) : undefined))
}

const unwrapCallInit = (ts: TsModule, init: TsExpression): CallNode | undefined => {
  let cur = unwrapExpr(ts, init)
  while (ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return ts.isCallExpression(cur) ? cur : undefined
}

export const collectPrincipalBindings = (ts: TsModule, sf: TsSourceFile, root: TsNode, localFns: ReadonlyMap<string, FnNode>): ReadonlyMap<string, number> => {
  const out = new Map<string, number>()
  walkLocal(ts, root, (n) => {
    if (!ts.isVariableDeclaration(n) || n.initializer === undefined) return
    const call = unwrapCallInit(ts, n.initializer)
    if (call !== undefined && !isExcludedBindingCall(ts, call, localFns)) addBindingNames(ts, n.name, n.getEnd(), out)
  })
  void sf
  return out
}

const authCalleeLabel = (ts: TsModule, sf: TsSourceFile, call: CallNode, localFns: ReadonlyMap<string, FnNode>, authFunctions?: ReadonlySet<string>): string | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  const rawText = callee.getText(sf).replace(/\s+/g, "")
  const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined
  const root = rootIdentName(ts, call.expression)
  const isConfigured = authFunctions !== undefined && (authFunctions.has(rawText) || (name !== undefined && authFunctions.has(name)))
  const isThrowing = name !== undefined && THROWING_AUTH_CALLEES.has(name)
  if (!isConfigured && !isThrowing) return undefined
  if (root !== undefined) {
    const local = localFns.get(root)
    if (local !== undefined && (isLocalNoopStub(ts, local) || (!isConfigured && !localFnThrows(ts, local)))) return undefined
  }
  return name ?? rawText
}

const isNullishOrFalse = (ts: TsModule, expr: TsExpression): boolean => {
  const inner = unwrapExpr(ts, expr)
  return inner.kind === ts.SyntaxKind.NullKeyword || inner.kind === ts.SyntaxKind.FalseKeyword || (ts.isIdentifier(inner) && inner.text === "undefined")
}

const isBindingRootExpr = (ts: TsModule, expr: TsExpression, condPos: number, bindings: ReadonlyMap<string, number>): boolean => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isCallExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  if (!ts.isIdentifier(cur)) return false
  const declEnd = bindings.get(cur.text)
  return declEnd !== undefined && condPos >= declEnd
}

const isFalsyGuardExpr = (ts: TsModule, expr: TsExpression, condPos: number, bindings: ReadonlyMap<string, number>): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (ts.isPrefixUnaryExpression(inner) && inner.operator === ts.SyntaxKind.ExclamationToken) {
    const op = unwrapExpr(ts, inner.operand)
    if (ts.isCallExpression(op) && ts.isIdentifier(op.expression) && op.expression.text === "Boolean" && op.arguments[0] !== undefined) {
      return isBindingRootExpr(ts, op.arguments[0], condPos, bindings)
    }
    return isBindingRootExpr(ts, op, condPos, bindings)
  }
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    if (op === ts.SyntaxKind.BarBarToken) return isFalsyGuardExpr(ts, inner.left, condPos, bindings) || isFalsyGuardExpr(ts, inner.right, condPos, bindings)
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) return isFalsyGuardExpr(ts, inner.left, condPos, bindings) && isFalsyGuardExpr(ts, inner.right, condPos, bindings)
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    if (isEq) {
      return (
        (isBindingRootExpr(ts, inner.left, condPos, bindings) && isNullishOrFalse(ts, inner.right)) ||
        (isBindingRootExpr(ts, inner.right, condPos, bindings) && isNullishOrFalse(ts, inner.left))
      )
    }
  }
  return false
}

const isTruthyGuardExpr = (ts: TsModule, expr: TsExpression, condPos: number, bindings: ReadonlyMap<string, number>): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (isBindingRootExpr(ts, inner, condPos, bindings)) return true
  if (ts.isCallExpression(inner) && ts.isIdentifier(inner.expression) && inner.expression.text === "Boolean" && inner.arguments[0] !== undefined) {
    return isBindingRootExpr(ts, inner.arguments[0], condPos, bindings)
  }
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) return isTruthyGuardExpr(ts, inner.left, condPos, bindings) || isTruthyGuardExpr(ts, inner.right, condPos, bindings)
    if (op === ts.SyntaxKind.BarBarToken) return isTruthyGuardExpr(ts, inner.left, condPos, bindings) && isTruthyGuardExpr(ts, inner.right, condPos, bindings)
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if (isNeq) {
      return (
        (isBindingRootExpr(ts, inner.left, condPos, bindings) && isNullishOrFalse(ts, inner.right)) ||
        (isBindingRootExpr(ts, inner.right, condPos, bindings) && isNullishOrFalse(ts, inner.left))
      )
    }
  }
  return false
}

const minPos = (cur: number | undefined, next: number): number => (cur === undefined || next < cur ? next : cur)

export const firstAuthPos = (
  ts: TsModule,
  sf: TsSourceFile,
  root: TsNode,
  localFns: ReadonlyMap<string, FnNode> = new Map(),
  principalBindings: ReadonlyMap<string, number> = new Map(),
  authFunctions?: ReadonlySet<string>
): number | undefined => {
  let earliest: number | undefined
  walkLocal(ts, root, (n) => {
    if (ts.isCallExpression(n) && authCalleeLabel(ts, sf, n, localFns, authFunctions) !== undefined) earliest = minPos(earliest, n.getStart(sf))
    else if (ts.isIfStatement(n) && isFalsyGuardExpr(ts, n.expression, n.expression.getStart(sf), principalBindings) && hasExitStmt(ts, n.thenStatement)) {
      earliest = minPos(earliest, n.getStart(sf))
    }
  })
  return earliest
}

const hasExitStmt = (ts: TsModule, node: TsNode): boolean => {
  let exits = false
  walkLocal(ts, node, (n) => {
    if (ts.isThrowStatement(n) || ts.isReturnStatement(n) || (ts.isCallExpression(n) && signalNameOf(ts, n) !== undefined)) exits = true
  })
  return exits
}

export const paramNamesOf = (ts: TsModule, fn: FnNode): ReadonlySet<string> => {
  const out = new Set<string>()
  const collect = (pat: import("typescript").BindingName): void => {
    if (ts.isIdentifier(pat)) out.add(pat.text)
    else pat.elements.forEach((el) => (ts.isBindingElement(el) ? collect(el.name) : undefined))
  }
  fn.parameters.forEach((p) => collect(p.name))
  return out
}

const varParentName = (ts: TsModule, node: TsNode): string => (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) ? node.name.text : "anonymous")
export const extractFnName = (ts: TsModule, fn: FnNode): string => (fn.name !== undefined && ts.isIdentifier(fn.name) ? fn.name.text : varParentName(ts, fn.parent))

export const isTopLevelExportedFn = (ts: TsModule, fn: FnNode): boolean => {
  if (ts.isFunctionDeclaration(fn)) return hasExportMod(ts, fn)
  const stmt = fn.parent?.parent?.parent
  return stmt !== undefined && ts.isVariableStatement(stmt) && hasExportMod(ts, stmt)
}

const isExportedStmtFn = (ts: TsModule, s: StmtNode): import("typescript").FunctionDeclaration | undefined => {
  if (ts.isFunctionDeclaration(s) && hasExportMod(ts, s)) return s
  return undefined
}
const varDeclFn = (ts: TsModule, d: import("typescript").VariableDeclaration): { readonly name: string; readonly fn: FnNode } | undefined => {
  if (!ts.isIdentifier(d.name) || d.initializer === undefined) return undefined
  const init = unwrapExpr(ts, d.initializer)
  return isFn(ts, init) ? { name: d.name.text, fn: init } : undefined
}
const exportedVarHandlers = (ts: TsModule, s: StmtNode): { readonly name: string; readonly fn: FnNode }[] => {
  if (!ts.isVariableStatement(s) || !hasExportMod(ts, s)) return []
  return s.declarationList.declarations.flatMap((d) => {
    const hit = varDeclFn(ts, d)
    return hit === undefined ? [] : [hit]
  })
}
export const collectExportedHandlers = (ts: TsModule, sf: TsSourceFile): { readonly name: string; readonly fn: FnNode }[] =>
  sf.statements.flatMap((s) => {
    const fn = isExportedStmtFn(ts, s)
    return fn?.name !== undefined ? [{ name: fn.name.text, fn }] : exportedVarHandlers(ts, s)
  })

export const createNextjsAuthClassifier = (
  localFns: ReadonlyMap<string, FnNode>,
  principalBindings: ReadonlyMap<string, number>,
  authFunctions?: ReadonlySet<string>
): CfgClassifier => ({
  classifyNode: (ts, sf, n) => {
    if (ts.isCallExpression(n)) {
      const a = authCalleeLabel(ts, sf, n, localFns, authFunctions)
      if (a !== undefined) return [{ kind: "event", event: "auth-check", line: lineOf(sf, n), label: `${a}()` }]
      const sig = signalNameOf(ts, n)
      if (sig !== undefined) return [{ kind: "event", event: "signal-throw", line: lineOf(sf, n), label: `${sig.name}()` }]
      if (isWriteCall(ts, n)) return [{ kind: "event", event: "db-write", line: lineOf(sf, n), label: n.expression.getText(sf).replace(/\s+/g, " ") }]
    }
    return ts.isTaggedTemplateExpression(n) && isSqlWriteTemplate(ts, n) ? [{ kind: "event", event: "db-write", line: lineOf(sf, n), label: "sql write" }] : []
  },
  classifyBranchRole: (ts, sf, cond): CfgBranchRole => {
    const pos = cond.getStart(sf)
    if (isFalsyGuardExpr(ts, cond, pos, principalBindings)) return "auth-guard-negated"
    return isTruthyGuardExpr(ts, cond, pos, principalBindings) ? "auth-guard-positive" : "none"
  },
})

export const nextjsAuthClassifier: CfgClassifier = createNextjsAuthClassifier(new Map(), new Map())

const collectCatchClauseLines = (ts: TsModule, sf: TsSourceFile, root: TsNode): ReadonlySet<number> => {
  const lines = new Set<number>()
  walkLocal(ts, root, (n) => {
    if (ts.isTryStatement(n) && n.catchClause !== undefined) lines.add(lineOf(sf, n.catchClause))
  })
  return lines
}
const patchSwallowedTryStmts = (stmts: readonly CfgStmt[], catchLines: ReadonlySet<number>): readonly CfgStmt[] =>
  stmts.map((s) => {
    if (s.kind === "if") return { ...s, thenBody: patchSwallowedTryStmts(s.thenBody, catchLines), elseBody: patchSwallowedTryStmts(s.elseBody, catchLines) }
    if (s.kind === "switch") {
      return { ...s, cases: s.cases.map((c) => ({ ...c, body: patchSwallowedTryStmts(c.body, catchLines) })), defaultBody: patchSwallowedTryStmts(s.defaultBody, catchLines) }
    }
    if (s.kind !== "try") return s
    const hasEmptyCatch = s.catchBody.length === 0 && catchLines.has(s.catchBranch.line)
    const catchBody: readonly CfgStmt[] = hasEmptyCatch
      ? [{ kind: "event", event: "catch-swallow", line: s.catchBranch.line, label: "swallowed catch" }]
      : patchSwallowedTryStmts(s.catchBody, catchLines)
    return { ...s, tryBody: patchSwallowedTryStmts(s.tryBody, catchLines), catchBody, finallyBody: patchSwallowedTryStmts(s.finallyBody, catchLines) }
  })
/** Preserve empty/logging `catch` blocks in auth CFG lowering so swallowed auth throws are still modeled. */
export const preserveSwallowedCatches = (ts: TsModule, sf: TsSourceFile, root: TsNode, cfg: CfgLowering): CfgLowering => {
  const catchLines = collectCatchClauseLines(ts, sf, root)
  return catchLines.size === 0 ? cfg : { ...cfg, stmts: patchSwallowedTryStmts(cfg.stmts, catchLines) }
}

export const simulateAuthCfg = (stmts: readonly CfgStmt[], env: ReadonlyMap<string, boolean>): { line: number; label: string } | undefined => {
  let auth = false
  let exited = false
  let hit: { line: number; label: string } | undefined
  const run = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "return" || s.kind === "throw") {
        exited = true
        continue
      }
      if (exited) continue
      if (s.kind === "event") {
        if (s.event === "signal-throw") exited = true
        else if (s.event === "auth-check") auth = true
        else if (s.event === "db-write" && !auth && hit === undefined) hit = { line: s.line, label: s.label }
      } else if (s.kind === "if") {
        const take = env.get(s.branch.varName) ?? false
        if ((take && s.branch.role === "auth-guard-positive") || (!take && s.branch.role === "auth-guard-negated")) auth = true
        run(take ? s.thenBody : s.elseBody)
      } else if (s.kind === "switch") {
        run(s.cases.find((c) => env.get(c.branch.varName) === true)?.body ?? s.defaultBody)
      } else if (s.kind === "try") {
        run(env.get(s.catchBranch.varName) && s.catchBody.length > 0 ? s.catchBody : s.tryBody)
        if (s.finallyBody.length > 0) {
          const sv = exited
          exited = false
          run(s.finallyBody)
          exited = sv || exited
        }
      }
    }
  }
  run(stmts)
  return hit
}
export const authMessageFor = (kindLabel: string, subject: string, safe: boolean, hasAuth: boolean): string =>
  safe
    ? `${kindLabel} "${subject}" verifies authentication before mutating persistent state.`
    : hasAuth
      ? `${kindLabel} "${subject}" calls auth check after a DB mutation. Move auth verification before every write.`
      : `${kindLabel} "${subject}" mutates persistent state without in-handler auth verification.`

export const signalNameOf = (ts: TsModule, call: CallNode): { readonly name: string; readonly kind: NextjsSignalKind } | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isIdentifier(callee)) return undefined
  const kind = CONTROL_FLOW_SIGNALS[callee.text]
  return kind !== undefined ? { name: callee.text, kind } : undefined
}
export const nextjsSignalClassifier: CfgClassifier = {
  classifyNode: (ts, sf, n) => {
    if (!ts.isCallExpression(n)) return []
    const sig = signalNameOf(ts, n)
    if (sig !== undefined) return [{ kind: "event", event: "signal-throw", line: lineOf(sf, n), label: `${sig.name}()` }]
    return ts.isIdentifier(n.expression) && RETHROW_HELPERS.has(n.expression.text)
      ? [{ kind: "event", event: "rethrow", line: lineOf(sf, n), label: `${n.expression.text}()` }]
      : []
  },
}
export const simulateSignalCfg = (stmts: readonly CfgStmt[], targetLine: number, env: ReadonlyMap<string, boolean>): boolean => {
  let signalThrown = false
  let swallowed = false
  let exited = false
  const hasRethrow = (list: readonly CfgStmt[]): boolean =>
    list.some((s) => s.kind === "throw" || (s.kind === "event" && s.event === "rethrow") || (s.kind === "if" && hasRethrow(env.get(s.branch.varName) ? s.thenBody : s.elseBody)))
  const run = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "return" || s.kind === "throw") {
        exited = true
        continue
      }
      if (exited) continue
      if (s.kind === "event") {
        if (s.event === "signal-throw" && s.line === targetLine) signalThrown = true
      } else if (s.kind === "if") run(env.get(s.branch.varName) ? s.thenBody : s.elseBody)
      else if (s.kind === "switch") run(s.cases.find((c) => env.get(c.branch.varName) === true)?.body ?? s.defaultBody)
      else if (s.kind === "try") {
        const before = signalThrown
        run(s.tryBody)
        if (!before && signalThrown && s.catchBody.length > 0) {
          if (!hasRethrow(s.catchBody)) swallowed = true
          signalThrown = false
        }
        if (s.finallyBody.length > 0) {
          const sv = exited
          exited = false
          run(s.finallyBody)
          exited = sv || exited
        }
      }
    }
  }
  run(stmts)
  return swallowed
}
export const signalMessage = (name: string, rethrows: boolean): string =>
  rethrows
    ? `${name}() inside try/catch is rethrown cleanly via throw/unstable_rethrow/isRedirectError.`
    : `${name}() inside try block is swallowed by catch without rethrowing (unstable_rethrow / isRedirectError / throw).`
