// lemmascript-exempt(io-adapter): Project metadata, Flight boundary detection, and Bayleaf/Z3 lowering for React 19 reconcile-hydration verification.
import { resolveLocalTsImport, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import {
  buildReconcileModule,
  checkKeyInjectivityZ3,
  isKernelActive,
  isSmtActive,
  maybePushReceipt,
  runKernelObligations,
  uniqueModuleName,
  type ReconcileObligations,
} from "./bayleaf-lower"
import type { ReactTreeDeepFinding, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"

export const PASCAL_RE = /^[A-Z][A-Za-z0-9_]*$/
const STATE_HOOK_RE = /\b(?:useState|useReducer|useRef|useEffect|useLayoutEffect|useTransition|useActionState|useOptimistic)\b/
const TIMER_SUB_RE = /\b(?:setInterval|setTimeout|addEventListener|subscribe|WebSocket|EventSource|requestAnimationFrame)\b/

export type Trait = { readonly stateful: boolean; readonly hasTimers: boolean; readonly usesMode: boolean }
export type ProjectMeta = { readonly clientFiles: ReadonlySet<string>; readonly componentHooks: ReadonlyMap<string, Trait> }
export type NamedNode = { readonly name: string; readonly node: TsNode }

export const isPascalId = (ts: TsModule, n: TsNode | undefined): n is import("typescript").Identifier => n !== undefined && ts.isIdentifier(n) && PASCAL_RE.test(n.text)
export const isAsyncFn = (ts: TsModule, node: TsNode): boolean =>
  (ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
export const isDirective = (ts: TsModule, s: TsNode | undefined, d: string): boolean =>
  s !== undefined && ts.isExpressionStatement(s) && ts.isStringLiteral(s.expression) && s.expression.text === d
export const hasDirective = (ts: TsModule, sf: TsSourceFile, d: string): boolean => isDirective(ts, sf.statements[0], d)
export const hasPascalName = (ts: TsModule, n: { readonly name?: import("typescript").Node }): string | undefined => (isPascalId(ts, n.name) ? n.name.text : undefined)

const varDeclPair = (ts: TsModule, decl: import("typescript").VariableDeclaration | undefined): NamedNode | undefined =>
  decl !== undefined && isPascalId(ts, decl.name) && decl.initializer !== undefined ? { name: decl.name.text, node: decl.initializer } : undefined
const extractVarComp = (ts: TsModule, stmt: TsNode): NamedNode | undefined => (ts.isVariableStatement(stmt) ? varDeclPair(ts, stmt.declarationList.declarations[0]) : undefined)
export const extractExportedOrLocal = (ts: TsModule, stmt: TsNode): NamedNode | undefined =>
  ts.isFunctionDeclaration(stmt) && isPascalId(ts, stmt.name) ? { name: stmt.name.text, node: stmt } : extractVarComp(ts, stmt)

const recordStmtComponent = (ts: TsModule, sf: TsSourceFile, stmt: TsNode, out: Map<string, Trait>): void => {
  const target = extractExportedOrLocal(ts, stmt)
  if (target === undefined) return
  const txt = sf.text.slice(target.node.pos, target.node.end)
  out.set(target.name, { stateful: STATE_HOOK_RE.test(txt), hasTimers: TIMER_SUB_RE.test(txt), usesMode: /\bmode\b|\bisVisible\b|\buseActivity\b/.test(txt) })
}

export const buildProjectMeta = (ts: TsModule, parsed: readonly { readonly path: string; readonly code: string; readonly sf: TsSourceFile }[]): ProjectMeta => {
  const clientFiles = new Set<string>()
  const componentHooks = new Map<string, Trait>()
  for (const item of parsed) {
    if (hasDirective(ts, item.sf, "use client")) clientFiles.add(item.path)
    item.sf.statements.forEach((stmt) => recordStmtComponent(ts, item.sf, stmt, componentHooks))
  }
  return { clientFiles, componentHooks }
}

const collectNamedBindings = (ts: TsModule, bindings: import("typescript").NamedImportBindings | undefined, out: Set<string>): void => {
  if (bindings !== undefined && ts.isNamedImports(bindings)) bindings.elements.forEach((el) => out.add(el.name.text))
}

const collectImportedNames = (ts: TsModule, clause: import("typescript").ImportClause, out: Set<string>): void => {
  if (clause.name !== undefined) out.add(clause.name.text)
  collectNamedBindings(ts, clause.namedBindings, out)
}

const isClientSpec = (spec: string, filePath: string, fileSet: ReadonlySet<string>, clientFiles: ReadonlySet<string>): boolean => {
  const resolved = resolveLocalTsImport(filePath, spec, fileSet)
  return (resolved !== undefined && clientFiles.has(resolved)) || /client/i.test(spec)
}

const isClientImportStmt = (
  ts: TsModule,
  stmt: TsNode,
  filePath: string,
  fileSet: ReadonlySet<string>,
  clientFiles: ReadonlySet<string>
): import("typescript").ImportClause | undefined =>
  ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && isClientSpec(stmt.moduleSpecifier.text, filePath, fileSet, clientFiles)
    ? stmt.importClause
    : undefined

export const collectClientImports = (ts: TsModule, sf: TsSourceFile, filePath: string, fileSet: ReadonlySet<string>, clientFiles: ReadonlySet<string>): Set<string> => {
  const imports = new Set<string>()
  sf.statements.forEach((stmt) => {
    const clause = isClientImportStmt(ts, stmt, filePath, fileSet, clientFiles)
    if (clause !== undefined) collectImportedNames(ts, clause, imports)
  })
  return imports
}

const hasAsyncComponent = (ts: TsModule, sf: TsSourceFile): boolean =>
  sf.statements.some((stmt) => {
    const comp = extractExportedOrLocal(ts, stmt)
    return comp !== undefined && isAsyncFn(ts, comp.node)
  })

export const isServerModule = (ts: TsModule, sf: TsSourceFile, clientImports: ReadonlySet<string>): boolean =>
  !hasDirective(ts, sf, "use client") && (hasAsyncComponent(ts, sf) || clientImports.size > 0)

export const buildProvedClaims = (files: readonly ReactTreeSourceFile[], findings: readonly ReactTreeDeepFinding[]): ReceiptClaim[] =>
  findings.length > 0
    ? []
    : [
        {
          subject: `${files.length} file(s)`,
          property: "React 19 keys, hydration determinism, Activity awareness, Flight props, and flushSync safety",
          level: "static-ir-proved" satisfies ProofLevel,
          detail:
            "No unstable or duplicate keys, index-keyed stateful lists, hydration mismatches, unsafe Activity children, non-serializable Flight props, or flushSync re-entry found.",
        },
      ]

const buildReconcileObs = (findings: readonly ReactTreeDeepFinding[]): ReconcileObligations => {
  const hasBadKey = findings.some((f) => f.code === "react-unstable-or-duplicate-key" || f.code === "react-index-key-stateful-list")
  const hasHyd = findings.some((f) => f.code === "react-hydration-nondeterministic-render")
  const hasFlight = findings.some((f) => f.code === "react-flight-non-serializable-prop")
  return {
    keys: [{ id: "KeyInj_0", kind: hasBadKey ? "duplicate" : "unique" }],
    identities: [],
    hydrations: [{ id: "HydDet_0", deterministic: !hasHyd }],
    flights: hasFlight ? [{ id: "FlightWire_0", kind: "function" }] : [],
  }
}

const runReconcileDafny = async (ob: ReconcileObligations, modName: string, opts: ReactTreeDeepOptions, receipts: EngineReceipt[]): Promise<boolean> => {
  const src = buildReconcileModule(modName, ob)
  if (src === undefined) return false
  const res = await runKernelObligations("react/ReconcileHydration", modName, src, "reconcile-hydration.dfy", opts)
  maybePushReceipt(receipts, res.receipt)
  return isKernelActive(res)
}

export const runReconcileKernel = async (
  findings: readonly ReactTreeDeepFinding[],
  opts: ReactTreeDeepOptions
): Promise<{ readonly receipts: EngineReceipt[]; readonly active: boolean }> => {
  const ob = buildReconcileObs(findings)
  const modName = uniqueModuleName("UserRecon", `${ob.keys[0]?.kind}_${ob.hydrations[0]?.deterministic}_${ob.flights.length}`)
  const receipts: EngineReceipt[] = []
  const dafnyActive = await runReconcileDafny(ob, modName, opts, receipts)
  const zr = await checkKeyInjectivityZ3(ob.keys, `screenproof/react-keys/${modName}`, opts)
  maybePushReceipt(receipts, zr.receipt)
  return { receipts, active: dafnyActive || isSmtActive(zr) }
}
