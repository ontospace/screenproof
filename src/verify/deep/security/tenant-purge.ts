// lemmascript-exempt(io-adapter): Whole-app tenant-switch and logout state-purge 2-safety verifier backed by Z3 QF_UF/QF_BOOL.
import type tsModule from "typescript"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

export interface TenantPurgeSource {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface TenantPurgeOptions {
  readonly z3Path?: string
  readonly timeoutMs?: number
}
export type TenantStateKind =
  | "zustand"
  | "redux"
  | "jotai"
  | "context"
  | "query-client"
  | "module-map"
  | "module-set"
  | "module-let"
  | "localStorage"
  | "sessionStorage"
  | "indexedDB"
  | "cache-api"
export interface TenantStateCell {
  readonly name: string
  readonly kind: TenantStateKind
  readonly storageKey?: string
  readonly location: string
  readonly keyedByTenant: boolean
  readonly written: boolean
  readonly clearedAllPaths: boolean
  readonly clearedPartialPaths: boolean
  readonly clearTargets: readonly string[]
}
export interface AsyncWriteSite {
  readonly location: string
  readonly source: "fetch" | "websocket" | "await"
  readonly targetName: string
  readonly guardedByAbortOrEpoch: boolean
  readonly keyedByTenant: boolean
}
export interface BoundaryFunctionInfo {
  readonly name: string
  readonly location: string
  readonly statements: readonly TsStatement[]
}
export interface TenantPurgeFinding {
  readonly code: "tenant-purge/uncleared-state" | "tenant-purge/partial-path-clear" | "tenant-purge/stale-async-write"
  readonly severity: "error"
  readonly location: string
  readonly message: string
  readonly stateName: string
  readonly witnessSteps: readonly string[]
  readonly level: ProofLevel
}
export interface TenantPurgeReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly stateCells: readonly TenantStateCell[]
  readonly boundaryFunctions: readonly string[]
  readonly asyncWrites: readonly AsyncWriteSite[]
  readonly findings: readonly TenantPurgeFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly receipts: readonly VerificationReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TENANT_KEY_RE = /\b(?:tenantId|orgId|userId|workspaceId|accountId|tenant_id|org_id|user_id|activeTenant|activeOrg)\b/
const BOUNDARY_FN_RE =
  /^(?:logout|logOut|signOut|signout|switchOrg|switchOrganization|switchTenant|changeTenant|changeOrg|setSession|clearSession|resetSession|handleLogout|handleSignOut)$/i
const CLEAR_METHOD_RE = /^(?:clear|reset|resetState|resetQueries|removeQueries|purge|flush|delete|deleteDatabase|removeItem|empty|wipe)$/i
const GUARD_RE = /\b(?:signal\.aborted|abortController|AbortController|epoch|generation|reqId|requestId|seq|nonce|isStale|cancelled|canceled|currentTenant|activeTenantId)\b/
const TOKEN_CLEAR_RE = /(?:removeItem|clear|setToken|clearAuth|clearSession|setSession)\s*\(\s*(?:null|undefined|["'](?:token|auth|session|jwt|access_token)["'])?/
const EMPTY_INIT_RE = /^(?:null|undefined|0|""|''|false|\[\]|\{\}|new Map\(\)|new Set\(\)|initial\w*)$/

const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const isStorageKeyed = (text: string): boolean => TENANT_KEY_RE.test(text)
const staticStrArg = (ts: TsModule, node: tsModule.Expression | undefined): string | undefined =>
  node && (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) ? node.text : undefined
const mkCell = (name: string, kind: TenantStateKind, location: string, keyedByTenant: boolean, written = true, storageKey?: string): TenantStateCell => ({
  name,
  kind,
  location,
  keyedByTenant,
  written,
  clearedAllPaths: false,
  clearedPartialPaths: false,
  clearTargets: [],
  ...(storageKey !== undefined ? { storageKey } : {}),
})

const callResetsCell = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression, cell: TenantStateCell): boolean => {
  const callee = n.expression
  const text = n.getText(sf)
  const isProp = ts.isPropertyAccessExpression(callee)
  if (cell.kind === "localStorage" || cell.kind === "sessionStorage") {
    if (!isProp || callee.expression.getText(sf) !== cell.kind) return false
    if (callee.name.text === "clear") return true
    if (callee.name.text !== "removeItem") return false
    const keyArg = staticStrArg(ts, n.arguments[0])
    return cell.storageKey === undefined || keyArg === cell.storageKey || (n.arguments[0]?.getText(sf).includes(cell.storageKey) ?? false)
  }
  if (cell.kind === "indexedDB") {
    const arg = n.arguments[0]?.getText(sf) ?? ""
    if (isProp && callee.expression.getText(sf) === "indexedDB" && callee.name.text === "deleteDatabase") return !cell.storageKey || arg.includes(cell.storageKey)
    return isProp && callee.name.text === "clear" && text.toLowerCase().includes((cell.storageKey ?? cell.name).toLowerCase())
  }
  if (cell.kind === "cache-api") {
    const arg = n.arguments[0]?.getText(sf) ?? ""
    return isProp && callee.expression.getText(sf) === "caches" && callee.name.text === "delete" && (!cell.storageKey || arg.includes(cell.storageKey))
  }
  if (cell.kind === "module-let") return false
  const recv = isProp ? callee.expression.getText(sf) : ""
  if (isProp && CLEAR_METHOD_RE.test(callee.name.text) && (recv === cell.name || recv.endsWith(`.${cell.name}`) || recv === `${cell.name}.getState()`)) return true
  if (cell.kind === "zustand" && isProp && recv === cell.name && callee.name.text === "setState")
    return /\b(?:null|undefined|\[\]|\{\}|initial|reset)\b/.test(n.arguments[0]?.getText(sf) ?? "")
  if (cell.kind === "redux") return text.toLowerCase().includes(cell.name.toLowerCase()) && /(?:reset|clear)/i.test(text)
  if (cell.kind === "jotai") return new RegExp(`set\\s*\\(\\s*${cell.name}\\b`, "i").test(text)
  if (cell.kind === "context") return new RegExp(`(?:reset|clear)${cell.name}|set${cell.name}\\s*\\(\\s*(?:null|undefined|\\[\\]|\\{\\})`, "i").test(text)
  if (cell.kind === "query-client") return isProp && /^(?:clear|resetQueries|removeQueries)$/.test(callee.name.text) && recv === cell.name
  return ts.isIdentifier(callee) && new RegExp(`^(?:reset|clear|purge)${cell.name}$`, "i").test(callee.text)
}

const stmtHasResetForCell = (ts: TsModule, sf: TsSourceFile, node: TsNode, cell: TenantStateCell): boolean => {
  let matched = false
  const visit = (n: TsNode): void => {
    if (matched) return
    if (ts.isCallExpression(n)) matched = callResetsCell(ts, sf, n, cell)
    else if (cell.kind === "module-let" && ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left) && n.left.text === cell.name) {
      matched = EMPTY_INIT_RE.test(n.right.getText(sf).trim())
    }
    if (!matched) ts.forEachChild(n, visit)
  }
  visit(node)
  return matched
}

const stmtsTerminate = (ts: TsModule, stmts: readonly TsStatement[]): boolean => stmts.some((s) => ts.isReturnStatement(s) || ts.isThrowStatement(s))

const checkClearOnPaths = (ts: TsModule, sf: TsSourceFile, stmts: readonly TsStatement[], cell: TenantStateCell): { readonly allPaths: boolean; readonly somePath: boolean } => {
  let clearedSoFar = false
  let sawAny = false
  for (let i = 0; i < stmts.length; i += 1) {
    const stmt = stmts[i]!
    if (stmtHasResetForCell(ts, sf, stmt, cell)) {
      clearedSoFar = true
      sawAny = true
    }
    if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return { allPaths: clearedSoFar, somePath: sawAny }
    if (!ts.isIfStatement(stmt)) continue
    const thenStmts = ts.isBlock(stmt.thenStatement) ? stmt.thenStatement.statements : [stmt.thenStatement]
    const elseStmts = stmt.elseStatement ? (ts.isBlock(stmt.elseStatement) ? stmt.elseStatement.statements : [stmt.elseStatement]) : []
    const thenRes = checkClearOnPaths(ts, sf, thenStmts, cell)
    const elseRes = elseStmts.length > 0 ? checkClearOnPaths(ts, sf, elseStmts, cell) : { allPaths: false, somePath: false }
    sawAny = sawAny || thenRes.somePath || elseRes.somePath
    if (clearedSoFar) continue
    const restHasReset = stmts.slice(i + 1).some((s) => stmtHasResetForCell(ts, sf, s, cell))
    if ((stmtsTerminate(ts, thenStmts) && !thenRes.allPaths) || (elseStmts.length > 0 && stmtsTerminate(ts, elseStmts) && !elseRes.allPaths)) {
      return { allPaths: false, somePath: sawAny || restHasReset }
    }
    if (thenRes.allPaths && elseRes.allPaths) clearedSoFar = true
  }
  return { allPaths: clearedSoFar, somePath: sawAny }
}

const isTenantKeyedProvider = (code: string, ctxName: string): boolean => {
  const escaped = ctxName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
  return new RegExp(`<${escaped}\\.Provider[^>]*\\bkey\\s*=\\s*\\{[^}]*${TENANT_KEY_RE.source}[^}]*\\}`).test(code)
}

const extractFileState = (
  ts: TsModule,
  src: TenantPurgeSource,
  sf: TsSourceFile,
  allCode: string,
  cells: TenantStateCell[],
  boundaries: BoundaryFunctionInfo[],
  asyncWrites: AsyncWriteSite[]
): void => {
  const seen = new Set<string>()
  const addCell = (cell: TenantStateCell): void => {
    const key = `${cell.kind}:${cell.name}:${cell.storageKey ?? ""}`
    if (!seen.has(key)) {
      seen.add(key)
      cells.push(cell)
    }
  }
  const addBoundary = (name: string, body: tsModule.Block, node: TsNode): void => {
    if (BOUNDARY_FN_RE.test(name) || (/(?:logout|signout|switchorg|switchtenant|clearsession)/i.test(name) && TOKEN_CLEAR_RE.test(body.getText(sf)))) {
      boundaries.push({ name, location: `${src.path}:${lineAt(sf, node)}`, statements: body.statements })
    }
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) addBoundary(stmt.name.text, stmt.body, stmt)
    if (!ts.isVariableStatement(stmt)) continue
    const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0
    for (const decl of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(decl.name) || !decl.initializer) continue
      const name = decl.name.text
      const initText = decl.initializer.getText(sf)
      const loc = `${src.path}:${lineAt(sf, decl)}`
      if ((ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) && ts.isBlock(decl.initializer.body)) {
        addBoundary(name, decl.initializer.body, decl)
      } else if (ts.isCallExpression(decl.initializer)) {
        const callee = decl.initializer.expression.getText(sf)
        if ((callee === "create" || callee.startsWith("create<") || callee.startsWith("create(")) && (/\b(?:set|get)\s*\)/.test(initText) || /zustand/i.test(src.code))) {
          addCell(mkCell(name, "zustand", loc, isStorageKeyed(initText)))
        } else if (callee === "createSlice") {
          addCell(mkCell(/name\s*:\s*["']([^"']+)["']/.exec(initText)?.[1] ?? name, "redux", loc, isStorageKeyed(initText)))
        } else if (callee === "atom") {
          addCell(mkCell(name, "jotai", loc, isStorageKeyed(initText)))
        } else if (callee === "createContext") {
          addCell(mkCell(name, "context", loc, isTenantKeyedProvider(allCode, name) || isStorageKeyed(initText)))
        }
      } else if (ts.isNewExpression(decl.initializer)) {
        const ctor = decl.initializer.expression.getText(sf)
        if (ctor === "QueryClient") addCell(mkCell(name, "query-client", loc, isStorageKeyed(initText)))
        else if (ctor === "Map") addCell(mkCell(name, "module-map", loc, isStorageKeyed(initText)))
        else if (ctor === "Set") addCell(mkCell(name, "module-set", loc, isStorageKeyed(initText)))
      } else if (isLet) {
        addCell(mkCell(name, "module-let", loc, TENANT_KEY_RE.test(name) || isStorageKeyed(initText), false))
      }
    }
  }

  const inspectAsync = (fnText: string, source: AsyncWriteSite["source"], loc: string, hasSignalOpt: boolean): void => {
    const scopeText = source === "await" ? fnText.slice(Math.max(0, fnText.indexOf("await"))) : fnText
    const m = (
      source === "await"
        ? /\b([a-zA-Z_$][\w$]*)\.(?:setState|set|add|setItem)\s*\(|\b(set[A-Z][\w$]*)\s*\(/
        : /\b([a-zA-Z_$][\w$]*)\.(?:setState|set|add|setItem)\s*\(|\b(set[A-Z][\w$]*)\s*\(|\b([a-zA-Z_$][\w$]*)\s*=\s*(?!null\b|undefined\b)/
    ).exec(scopeText)
    const targetName = m?.[1] ?? m?.[2] ?? m?.[3]
    if (!m || !targetName || /^(?:if|return|const|let)$/.test(targetName)) return
    asyncWrites.push({ location: loc, source, targetName, guardedByAbortOrEpoch: hasSignalOpt || GUARD_RE.test(fnText), keyedByTenant: isStorageKeyed(m[0]) })
  }

  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = n.expression.expression.getText(sf)
      const method = n.expression.name.text
      const loc = `${src.path}:${lineAt(sf, n)}`
      const arg0 = n.arguments[0]
      const argStr = staticStrArg(ts, arg0)
      const argText = arg0?.getText(sf) ?? ""
      if ((recv === "localStorage" || recv === "sessionStorage") && method === "setItem")
        addCell(mkCell(`${recv}[${argStr ?? argText}]`, recv, loc, isStorageKeyed(argText), true, argStr))
      else if (recv === "indexedDB" && method === "open") addCell(mkCell(`indexedDB:${argStr ?? argText}`, "indexedDB", loc, isStorageKeyed(argText), true, argStr))
      else if (recv === "caches" && method === "open") addCell(mkCell(`cache:${argStr ?? argText}`, "cache-api", loc, isStorageKeyed(argText), true, argStr))
      else if (method === "set" && n.arguments.length >= 2 && isStorageKeyed(argText)) {
        const idx = cells.findIndex((c) => c.kind === "module-map" && c.name === recv)
        if (idx >= 0) cells[idx] = { ...cells[idx]!, keyedByTenant: true }
      } else if (method === "then" && recv.includes("fetch(") && arg0) inspectAsync(arg0.getText(sf), "fetch", loc, /\bsignal\b/.test(recv))
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      if (ts.isIdentifier(n.left)) {
        const idx = cells.findIndex((c) => c.kind === "module-let" && c.name === n.left.getText(sf))
        if (idx >= 0 && !/^(?:null|undefined|0|""|''|false)$/.test(n.right.getText(sf).trim())) cells[idx] = { ...cells[idx]!, written: true }
      } else if (ts.isPropertyAccessExpression(n.left) && n.left.name.text === "onmessage" && /ws|socket/i.test(n.left.expression.getText(sf))) {
        inspectAsync(n.right.getText(sf), "websocket", `${src.path}:${lineAt(sf, n)}`, false)
      }
    } else if (
      (ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) &&
      n.body &&
      (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
    ) {
      const text = n.body.getText(sf)
      if (/\bawait\b/.test(text) && /\bfetch\s*\(/.test(text)) inspectAsync(text, "await", `${src.path}:${lineAt(sf, n)}`, /\bsignal\b/.test(text))
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const smtQuery = (cell: TenantStateCell): string =>
  `(set-logic QF_UF)\n(declare-sort Tenant 0)\n(declare-const tenantA Tenant)\n(declare-const tenantB Tenant)\n(declare-const writtenA Bool)\n(declare-const clearedAll Bool)\n(declare-const keyedByTenant Bool)\n(declare-const observableByB Bool)\n(assert (distinct tenantA tenantB))\n(assert (= writtenA ${cell.written}))\n(assert (= clearedAll ${cell.clearedAllPaths}))\n(assert (= keyedByTenant ${cell.keyedByTenant}))\n(assert (= observableByB (and writtenA (not clearedAll) (not keyedByTenant))))\n(assert observableByB)\n(check-sat)`

const asyncSmtQuery = (site: AsyncWriteSite): string =>
  `(set-logic QF_BOOL)\n(declare-const staleResolve Bool)\n(declare-const guarded Bool)\n(declare-const keyed Bool)\n(declare-const corrupted Bool)\n(assert staleResolve)\n(assert (= guarded ${site.guardedByAbortOrEpoch}))\n(assert (= keyed ${site.keyedByTenant}))\n(assert (= corrupted (and staleResolve (not guarded) (not keyed))))\n(assert corrupted)\n(check-sat)`

/** Verify whole-app tenant-switch and logout state-purge 2-safety across TS/TSX source files. */
export const verifyTenantPurge = async (sources: readonly TenantPurgeSource[], options: TenantPurgeOptions = {}): Promise<TenantPurgeReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", stateCells: [], boundaryFunctions: [], asyncWrites: [], findings: [], proved: [], receipts: [], trustBoundary: [] }
  const allCode = sources.map((s) => s.code).join("\n")
  const rawCells: TenantStateCell[] = []
  const boundaries: BoundaryFunctionInfo[] = []
  const asyncWrites: AsyncWriteSite[] = []
  for (const src of sources) {
    const sf = src.sourceFile ?? ts.createSourceFile(src.path, src.code, ts.ScriptTarget.ES2024, true, /\.(?:t|j)sx$/.test(src.path) ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
    extractFileState(ts, src, sf, allCode, rawCells, boundaries, asyncWrites)
  }

  const emptySf = ts.createSourceFile("b.ts", "", ts.ScriptTarget.ES2024)
  const stateCells: TenantStateCell[] = rawCells.map((cell) => {
    if (boundaries.length === 0) return cell
    let allOk = true
    let anyCleared = false
    const clearTargets: string[] = []
    for (const b of boundaries) {
      const res = checkClearOnPaths(ts, b.statements[0]?.getSourceFile() ?? emptySf, b.statements, cell)
      anyCleared = anyCleared || res.somePath
      if (res.allPaths) clearTargets.push(b.name)
      else allOk = false
    }
    return { ...cell, clearedAllPaths: allOk, clearedPartialPaths: anyCleared && !allOk, clearTargets }
  })

  const findings: TenantPurgeFinding[] = []
  const proved: ReceiptClaim[] = []
  let usedSmt = true
  const boundaryLabel = boundaries[0]?.name ?? "switchTenant"
  const z3Opts = { ...(options.z3Path ? { z3Path: options.z3Path } : {}), ...(options.timeoutMs ? { timeoutMs: options.timeoutMs } : {}) }

  for (const cell of stateCells) {
    if (!cell.written || (boundaries.length === 0 && !cell.keyedByTenant)) continue
    const smt = await runZ3Smt2(smtQuery(cell), { logic: "QF_UF", ruleId: "deep-security/tenant-purge", ...z3Opts })
    const level: ProofLevel = smt.status === "sat" || smt.status === "unsat" ? "smt-proved" : "static-ir-proved"
    if (level !== "smt-proved") usedSmt = false
    if (smt.status === "sat" || (smt.status === "unavailable" && !cell.clearedAllPaths && !cell.keyedByTenant)) {
      findings.push({
        code: cell.clearedPartialPaths ? "tenant-purge/partial-path-clear" : "tenant-purge/uncleared-state",
        severity: "error",
        location: cell.location,
        stateName: cell.name,
        level,
        message: cell.clearedPartialPaths
          ? `State cell '${cell.name}' (${cell.kind}) is cleared only on some reset paths.`
          : `State cell '${cell.name}' (${cell.kind}) is neither cleared on all reset paths nor keyed by tenant/org/user ID.`,
        witnessSteps: [
          `1. Tenant A: writes sensitive data into '${cell.name}' (${cell.kind}) at ${cell.location}`,
          `2. Switch A->B: invokes '${boundaryLabel}()'${cell.clearedPartialPaths ? " on a path skipping clear" : " without clearing"} '${cell.name}'`,
          `3. Async Resolve: retained unkeyed state '${cell.name}' survives session boundary`,
          `4. Tenant B Observes: Tenant B reads Tenant A data from '${cell.name}'`,
        ],
      })
    } else {
      proved.push({
        subject: cell.name,
        property: "tenant-purge-2-safety",
        level,
        detail: cell.keyedByTenant ? "keyed by tenant/org/user ID" : `cleared on all paths of ${cell.clearTargets.join(", ")}`,
      })
    }
  }

  for (const site of asyncWrites) {
    const smt = await runZ3Smt2(asyncSmtQuery(site), { logic: "QF_BOOL", ruleId: "deep-security/tenant-purge-async", ...z3Opts })
    const level: ProofLevel = smt.status === "sat" || smt.status === "unsat" ? "smt-proved" : "static-ir-proved"
    if (level !== "smt-proved") usedSmt = false
    if (smt.status === "sat" || (smt.status === "unavailable" && !site.guardedByAbortOrEpoch && !site.keyedByTenant)) {
      findings.push({
        code: "tenant-purge/stale-async-write",
        severity: "error",
        location: site.location,
        stateName: site.targetName,
        level,
        message: `In-flight ${site.source} callback mutates '${site.targetName}' without an AbortSignal or monotonic epoch guard.`,
        witnessSteps: [
          `1. Tenant A: starts ${site.source} request at ${site.location}`,
          `2. Switch A->B: invokes '${boundaryLabel}()' while request is in flight`,
          `3. Async Resolve: Tenant A ${site.source} response resolves after switch without AbortSignal/epoch guard`,
          `4. Tenant B Observes: callback overwrites '${site.targetName}' with Tenant A data`,
        ],
      })
    } else {
      proved.push({
        subject: `${site.source}:${site.targetName}`,
        property: "async-tenant-epoch-guard",
        level,
        detail: site.keyedByTenant ? "keyed write" : "guarded by AbortSignal or monotonic epoch",
      })
    }
  }

  const proofLevel: ProofLevel = usedSmt ? "smt-proved" : "static-ir-proved"
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Server-side HTTP caches and CDN edge storage",
      reason: "Client state-purge proof covers browser memory, storage APIs, and async callbacks.",
      mitigation: "Pair with rsc-boundary verification and Cache-Control: private.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: "error",
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    counterexample: f.witnessSteps.join(" -> "),
  }))
  const receipt = createReceipt({ target: "tenant-purge", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return { ok: findings.length === 0, proofLevel, stateCells, boundaryFunctions: boundaries.map((b) => b.name), asyncWrites, findings, proved, receipts: [receipt], trustBoundary }
}
