// Z3 QF_LIA evaluation, inconclusive handling, and receipt helpers for CFG-lowered tenant-purge verifier.
import type * as tsModule from "../../../lang/ts"
import { createReceipt, type ProofLevel, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../../../receipt"
import type { SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import type { SmtRunOptions } from "../../smt"
import { runZ3Smt2 } from "../../smt"
import { buildAsyncCfgSmt2, extractAsyncModelWitness, type AsyncCfgInput } from "./tenant-purge-async-cfg"
import { buildCellCfgSmt2, extractCellModelWitness, type BoundaryCfgInput } from "./tenant-purge-cfg"
import type { BoundaryVarFacts, TenantKeySite, TenantStateKind } from "./tenant-purge-paths"
import { exprReferencesTenantVar, isNonTenantAsyncTarget, leafName, makeKeySite } from "./tenant-purge-paths"

export type { TenantKeySite, TenantStateKind } from "./tenant-purge-paths"
export { buildSecurityZ3Opts } from "./z3-opts"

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
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}
export interface TenantStateCell {
  readonly name: string
  readonly kind: TenantStateKind
  readonly storageKey?: string
  readonly location: string
  readonly keyedByTenant: boolean
  readonly keySites: readonly TenantKeySite[]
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
  readonly keySite?: TenantKeySite
  readonly callbackStatements: readonly TsStatement[]
  readonly callbackExpr?: tsModule.Expression
  readonly enclosingBeforeStatements: readonly TsStatement[]
  readonly mutationNode: tsModule.Node
  readonly sourceFile: TsSourceFile
  readonly hasSignalOpt: boolean
}
export interface BoundaryFunctionInfo {
  readonly name: string
  readonly location: string
  readonly statements: readonly TsStatement[]
  readonly sourceFile: TsSourceFile
}
export interface TenantPurgeFinding {
  readonly code: "tenant-purge/uncleared-state" | "tenant-purge/partial-path-clear" | "tenant-purge/stale-async-write"
  readonly severity: "error" | "inconclusive"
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

export interface CellEvalOutcome {
  readonly cell: TenantStateCell
  readonly isSmt: boolean
}

export const evalCellCfg = async (
  ts: typeof tsModule,
  cell: TenantStateCell,
  boundaries: readonly BoundaryCfgInput[],
  fallbackSf: TsSourceFile,
  z3Opts: SmtRunOptions,
  findings: TenantPurgeFinding[],
  proved: ReceiptClaim[]
): Promise<CellEvalOutcome> => {
  const built = buildCellCfgSmt2(ts, cell, boundaries, fallbackSf)
  if (built.kind === "unsupported") {
    findings.push({
      code: "tenant-purge/uncleared-state",
      severity: "inconclusive",
      location: cell.location,
      stateName: cell.name,
      level: "static-ir-proved",
      message: `Could not verify state cell '${cell.name}' (${cell.kind}): ${built.reason}.`,
      witnessSteps: [],
    })
    return { cell, isSmt: false }
  }
  const smt = await runZ3Smt2(built.smt2, { ...z3Opts, ruleId: "deep-security/tenant-purge" })
  if (smt.status === "unsat") {
    const updated: TenantStateCell = {
      ...cell,
      clearedAllPaths: !built.meta.hasTenantKeyBinding,
      clearedPartialPaths: false,
      clearTargets: built.meta.hasTenantKeyBinding ? [] : built.meta.boundaryNames,
    }
    proved.push({
      subject: cell.name,
      property: "tenant-purge-2-safety",
      level: "smt-proved",
      detail: built.meta.hasTenantKeyBinding
        ? `keyed by tenant identifier (${built.meta.keySiteLabel})`
        : `cleared on all lowered CFG paths of ${built.meta.boundaryNames.join(", ")}`,
    })
    return { cell: updated, isSmt: true }
  }
  if (smt.status === "sat") {
    const partial = built.meta.sawAnyClear
    const updated: TenantStateCell = { ...cell, clearedAllPaths: false, clearedPartialPaths: partial, clearTargets: [] }
    const boundaryLabel = built.meta.boundaryNames[0] ?? "switchTenant"
    findings.push({
      code: partial ? "tenant-purge/partial-path-clear" : "tenant-purge/uncleared-state",
      severity: "error",
      location: cell.location,
      stateName: cell.name,
      level: "smt-proved",
      message: partial
        ? `State cell '${cell.name}' (${cell.kind}) is cleared only on some reset paths.`
        : `State cell '${cell.name}' (${cell.kind}) violates 2-tenant non-interference after '${boundaryLabel}()'.`,
      witnessSteps: extractCellModelWitness(smt.model, built.meta, cell, partial),
    })
    return { cell: updated, isSmt: true }
  }
  findings.push({
    code: "tenant-purge/uncleared-state",
    severity: "inconclusive",
    location: cell.location,
    stateName: cell.name,
    level: "static-ir-proved",
    message: `Z3 returned ${smt.status} for state cell '${cell.name}' (${cell.kind})${smt.reason !== undefined ? `: ${smt.reason}` : ""}.`,
    witnessSteps: [],
  })
  return { cell, isSmt: false }
}

export const evalAsyncCfg = async (
  ts: typeof tsModule,
  site: AsyncWriteSite,
  boundaryLabel: string,
  z3Opts: SmtRunOptions,
  findings: TenantPurgeFinding[],
  proved: ReceiptClaim[],
  boundaryFacts?: BoundaryVarFacts
): Promise<{ readonly isSmt: boolean; readonly guarded: boolean }> => {
  const input: AsyncCfgInput = {
    location: site.location,
    source: site.source,
    targetName: site.targetName,
    ...(site.keySite !== undefined ? { keySite: site.keySite } : {}),
    callbackStatements: site.callbackStatements,
    ...(site.callbackExpr !== undefined ? { callbackExpr: site.callbackExpr } : {}),
    enclosingBeforeStatements: site.enclosingBeforeStatements,
    mutationNode: site.mutationNode,
    sourceFile: site.sourceFile,
    hasSignalOpt: site.hasSignalOpt,
    ...(boundaryFacts !== undefined ? { boundaryFacts } : {}),
  }
  const built = buildAsyncCfgSmt2(ts, input)
  if (built.kind === "unsupported") {
    findings.push({
      code: "tenant-purge/stale-async-write",
      severity: "inconclusive",
      location: site.location,
      stateName: site.targetName,
      level: "static-ir-proved",
      message: `Could not verify in-flight ${site.source} callback mutating '${site.targetName}': ${built.reason}.`,
      witnessSteps: [],
    })
    return { isSmt: false, guarded: false }
  }
  const smt = await runZ3Smt2(built.smt2, { ...z3Opts, ruleId: "deep-security/tenant-purge-async" })
  if (smt.status === "unsat") {
    proved.push({
      subject: `${site.source}:${site.targetName}`,
      property: "async-tenant-epoch-guard",
      level: "smt-proved",
      detail: built.meta.hasTenantKeyBinding ? "tenant-keyed write" : "guarded on all lowered async CFG paths",
    })
    return { isSmt: true, guarded: true }
  }
  if (smt.status === "sat") {
    findings.push({
      code: "tenant-purge/stale-async-write",
      severity: "error",
      location: site.location,
      stateName: site.targetName,
      level: "smt-proved",
      message: `In-flight ${site.source} callback mutates '${site.targetName}' without an AbortSignal, epoch, or tenant guard on all paths.`,
      witnessSteps: extractAsyncModelWitness(smt.model, built.meta, site, boundaryLabel),
    })
    return { isSmt: true, guarded: false }
  }
  findings.push({
    code: "tenant-purge/stale-async-write",
    severity: "inconclusive",
    location: site.location,
    stateName: site.targetName,
    level: "static-ir-proved",
    message: `Z3 returned ${smt.status} for in-flight ${site.source} write to '${site.targetName}'${smt.reason !== undefined ? `: ${smt.reason}` : ""}.`,
    witnessSteps: [],
  })
  return { isSmt: false, guarded: false }
}

export const finalizeTenantReport = (
  stateCells: readonly TenantStateCell[],
  boundaries: readonly BoundaryFunctionInfo[],
  asyncWrites: readonly AsyncWriteSite[],
  findings: readonly TenantPurgeFinding[],
  proved: readonly ReceiptClaim[],
  proofLevel: ProofLevel
): TenantPurgeReport => {
  const trustBoundary: readonly TrustBoundaryItem[] = [
    {
      surface: "Server-side HTTP caches and CDN edge storage",
      reason: "2-tenant non-interference hyperproperty covers browser memory, storage APIs, and async callbacks.",
      mitigation: "Pair with rsc-boundary verification and Cache-Control: private.",
    },
  ]
  const receiptFindings: ReceiptFinding[] = findings.map((f) => ({
    severity: f.severity,
    code: f.code,
    location: f.location,
    message: f.message,
    level: f.level,
    ...(f.witnessSteps.length > 0 ? { counterexample: f.witnessSteps.join(" -> ") } : {}),
  }))
  const receipt = createReceipt({ target: "tenant-purge", proved, trustBoundary, findings: receiptFindings, ...(proofLevel === "smt-proved" ? { engine: "z3" } : {}) })
  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel,
    stateCells,
    boundaryFunctions: boundaries.map((b) => b.name),
    asyncWrites,
    findings,
    proved,
    receipts: [receipt],
    trustBoundary,
  }
}

const HOOK_SETTER_CALLEES = new Set(["useState", "useReducer", "React.useState", "React.useReducer"])

export const collectHookSetters = (ts: typeof tsModule, sf: tsModule.SourceFile): Set<string> => {
  const out = new Set<string>()
  const walk = (n: tsModule.Node): void => {
    if (
      ts.isVariableDeclaration(n) &&
      ts.isArrayBindingPattern(n.name) &&
      n.initializer !== undefined &&
      ts.isCallExpression(n.initializer) &&
      HOOK_SETTER_CALLEES.has(n.initializer.expression.getText(sf))
    ) {
      const s = n.name.elements[1]
      if (s !== undefined && ts.isBindingElement(s) && ts.isIdentifier(s.name!)) out.add(s.name!.text)
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return out
}

export const collectLocalDeclaredIds = (ts: typeof tsModule, scope: tsModule.Node): Set<string> => {
  const out = new Set<string>()
  const walk = (n: tsModule.Node): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) out.add(n.name.text)
    if (ts.isParameter(n) && ts.isIdentifier(n.name)) out.add(n.name.text)
    ts.forEachChild(n, walk)
  }
  walk(scope)
  return out
}

const ASYNC_WRITE_METHODS = new Set(["setState", "set", "add", "setItem"])

export interface AsyncMutHit {
  readonly name: string
  readonly text: string
  readonly node: tsModule.Node
  readonly keySite?: TenantKeySite
}

const matchPropAsync = (ts: typeof tsModule, sf: TsSourceFile, n: tsModule.Node, loc: string): AsyncMutHit | undefined => {
  if (!ts.isCallExpression(n) || !ts.isPropertyAccessExpression(n.expression)) return undefined
  const method = n.expression.name.text
  if (!ASYNC_WRITE_METHODS.has(method)) return undefined
  const keyExpr = method === "set" || method === "setItem" ? n.arguments[0] : n
  const keySite = keyExpr !== undefined && exprReferencesTenantVar(ts, keyExpr) ? makeKeySite(ts, sf, keyExpr, loc) : undefined
  return { name: n.expression.expression.getText(sf), text: n.getText(sf), node: n, ...(keySite !== undefined ? { keySite } : {}) }
}

const matchIdentAsync = (ts: typeof tsModule, sf: TsSourceFile, n: tsModule.Node, hs: ReadonlySet<string>, localIds: ReadonlySet<string>): AsyncMutHit | undefined => {
  if (ts.isCallExpression(n)) {
    const leaf = leafName(ts, n.expression)
    return ts.isIdentifier(n.expression) && leaf.startsWith("set") && !hs.has(leaf) ? { name: leaf, text: n.getText(sf), node: n } : undefined
  }
  if (ts.isBinaryExpression(n)) {
    const name = leafName(ts, n.left)
    return n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left) && !localIds.has(name) ? { name, text: n.getText(sf), node: n } : undefined
  }
  return undefined
}

export const findFirstMutationIn = (
  ts: typeof tsModule,
  sf: TsSourceFile,
  scope: tsModule.Node,
  hs: ReadonlySet<string>,
  localIds: ReadonlySet<string>,
  loc: string,
  skipBeforePos?: number,
  isLocalBinding?: (name: string, node: tsModule.Node, viaMember: boolean) => boolean
): AsyncMutHit | undefined => {
  let hit: AsyncMutHit | undefined
  const rootOf = (name: string): string => name.split(/[.[(!]/)[0] ?? name
  const walk = (n: tsModule.Node): void => {
    if (hit !== undefined) return
    if (skipBeforePos !== undefined && n.end <= skipBeforePos) return
    const cand = matchPropAsync(ts, sf, n, loc) ?? matchIdentAsync(ts, sf, n, hs, localIds)
    const local = cand !== undefined && isLocalBinding?.(rootOf(cand.name), n, !ts.isBinaryExpression(n)) === true
    if (cand !== undefined && !local && !isNonTenantAsyncTarget(leafName(ts, ts.isCallExpression(n) ? n.expression : n)) && !isNonTenantAsyncTarget(cand.name)) {
      hit = cand
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(scope)
  return hit
}
