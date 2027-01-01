// CFG resource typestate verifier lowered to Bayleaf Dafny path-reachability and 2-thread SAB race interleaving.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { lineOf, parseSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { loadTypeScript } from "../../hir"
import {
  GLTF_IMPORT_RE,
  addEscapedCollectionArgs,
  collectSabSites,
  collectVarKinds,
  solveResourceObligations,
  type CfgGraph,
  type CfgNode,
  type CfgOp,
  type EdgeKind,
  type ResourceKind,
  type ResourceMeta,
  type ResourceTypestateFinding,
  type ResourceTypestateFindingCode,
} from "./resource-typestate-cfg"

export type { ResourceTypestateFinding, ResourceTypestateFindingCode }

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsStatement = import("typescript").Statement
type TsExpression = import("typescript").Expression

export interface ResourceTypestateInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly isWorker?: boolean
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export interface ResourceTypestateReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly ResourceTypestateFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Dynamic aliasing and cross-module resource lifetimes",
    reason: "Intra-module CFG paths and 2-thread SAB interleavings are lowered to Bayleaf Dafny; functions exceeding the branch budget fall back to fixed-point dataflow.",
    mitigation: "Avoid escaping unowned handles through untyped collections or global singletons.",
  },
]
const CALL_ACQUIRE: Readonly<Record<string, ResourceKind>> = {
  createObjectURL: "objectURL",
  getUserMedia: "mediaStream",
  getDisplayMedia: "mediaStream",
  createBuffer: "gpuResource",
  createTexture: "gpuResource",
  getReader: "streamReader",
}
const CTOR_ACQUIRE: Readonly<Record<string, ResourceKind>> = {
  ResizeObserver: "observer",
  IntersectionObserver: "observer",
  MutationObserver: "observer",
  AudioContext: "audioContext",
  webkitAudioContext: "audioContext",
  WebSocket: "socket",
  EventSource: "socket",
}
const RELEASE_METHODS = new Set(["disconnect", "destroy", "close", "releaseLock", "stop"])
const TRACK_METHODS = new Set(["getTracks", "getVideoTracks", "getAudioTracks"])
const BUFFER_CTORS = new Set(["ArrayBuffer", "Uint8Array", "Int32Array", "Float32Array", "Float64Array"])

const NON_BROWSER_PATH_RE = /(?:^|\/)(?:scripts|setup|bin|cli|tools)\//i
const NODE_BUN_IMPORT_RE = /from\s+["'](?:node:[^"']+|bun(?::[^"']+)?)["']/
const PW_EVAL_METHODS = new Set(["evaluate", "evaluateHandle", "addInitScript", "$eval", "$$eval"])

const isPlaywrightEvaluateArg = (ts: TsModule, node: TsNode): boolean => {
  const p = node.parent
  return p !== undefined && ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && PW_EVAL_METHODS.has(p.expression.name.text)
}

const detectAcquire = (
  ts: TsModule,
  sf: TsSourceFile,
  expr: TsExpression,
  hasGltfImport: boolean,
  gltfDocVars: ReadonlySet<string>,
  gpuDeviceVars: ReadonlySet<string>
): ResourceKind | undefined => {
  const inner = ts.isAwaitExpression(expr) ? expr.expression : expr
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const method = inner.expression.name.text
    if (!Object.hasOwn(CALL_ACQUIRE, method)) return undefined
    if (method === "createBuffer") {
      const recv = inner.expression.expression
      const recvText = recv.getText(sf)
      if (gltfDocVars.has(recvText) || /\b(?:gltf|document)\b/i.test(recvText)) return undefined
      if (hasGltfImport && !gpuDeviceVars.has(recvText) && !/\b(?:device|gpu)\b/i.test(recvText)) return undefined
    }
    const kind = CALL_ACQUIRE[method]
    const isObjUrl = method !== "createObjectURL" || inner.expression.expression.getText(sf) === "URL"
    return isObjUrl ? kind : undefined
  }
  if (!ts.isNewExpression(inner)) return undefined
  const ctor = inner.expression.getText(sf)
  return Object.hasOwn(CTOR_ACQUIRE, ctor) ? CTOR_ACQUIRE[ctor] : undefined
}

const isDerivedTracks = (ts: TsModule, expr: TsExpression): string | undefined => {
  if (!ts.isCallExpression(expr) || !ts.isPropertyAccessExpression(expr.expression)) return undefined
  return TRACK_METHODS.has(expr.expression.name.text) && ts.isIdentifier(expr.expression.expression) ? expr.expression.expression.text : undefined
}

const addReleaseCall = (ts: TsModule, sf: TsSourceFile, n: import("typescript").CallExpression, helperReleases: ReadonlyMap<string, number>, out: Set<string>): void => {
  if (ts.isIdentifier(n.expression)) {
    const idx = helperReleases.get(n.expression.text)
    const arg = idx !== undefined ? n.arguments[idx] : undefined
    if (arg && ts.isIdentifier(arg)) out.add(arg.text)
    return
  }
  if (!ts.isPropertyAccessExpression(n.expression)) return
  const recv = n.expression.expression
  const m = n.expression.name.text
  if (m === "revokeObjectURL" && recv.getText(sf) === "URL" && n.arguments[0] && ts.isIdentifier(n.arguments[0])) out.add(n.arguments[0].text)
  if (RELEASE_METHODS.has(m) && ts.isIdentifier(recv)) out.add(recv.text)
  if (ts.isPropertyAccessExpression(recv) && ts.isIdentifier(recv.expression)) {
    const isStopTracks = m === "stop" || (m === "forEach" && TRACK_METHODS.has(recv.name.text) && /\.\s*stop\s*\(/.test(n.arguments[0]?.getText(sf) ?? ""))
    if (isStopTracks) out.add(recv.expression.text)
  }
}

const collectReleasedVars = (ts: TsModule, sf: TsSourceFile, node: TsNode, helperReleases: ReadonlyMap<string, number>): ReadonlySet<string> => {
  const out = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) addReleaseCall(ts, sf, n, helperReleases, out)
    ts.forEachChild(n, visit)
  }
  visit(node)
  return out
}

const collectHelperReleases = (ts: TsModule, sf: TsSourceFile): Map<string, number> => {
  const map = new Map<string, number>()
  const inspect = (name: string, params: readonly import("typescript").ParameterDeclaration[], body: TsNode): void => {
    params.forEach((p, i) => {
      if (ts.isIdentifier(p.name) && collectReleasedVars(ts, sf, body, new Map()).has(p.name.text)) map.set(name, i)
    })
  }
  ts.forEachChild(sf, (s) => {
    if (ts.isFunctionDeclaration(s) && s.name && s.body) inspect(s.name.text, s.parameters, s.body)
    if (!ts.isVariableStatement(s)) return
    for (const d of s.declarationList.declarations) {
      const init = d.initializer
      if (ts.isIdentifier(d.name) && init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) inspect(d.name.text, init.parameters, init.body)
    }
  })
  return map
}

const pushIdentNames = (ts: TsModule, arr: import("typescript").ArrayLiteralExpression, out: string[]): void => {
  for (const el of arr.elements) if (ts.isIdentifier(el)) out.push(el.text)
}

const extractTransferList = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression): string[] => {
  const arg = call.arguments[1]
  if (!arg) return []
  const isPost = ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "postMessage"
  const isClone = ts.isIdentifier(call.expression) && call.expression.text === "structuredClone"
  if (!isPost && !isClone) return []
  const out: string[] = []
  if (isPost && ts.isArrayLiteralExpression(arg)) pushIdentNames(ts, arg, out)
  if (ts.isObjectLiteralExpression(arg)) {
    const tp = arg.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf) === "transfer")
    if (tp && ts.isPropertyAssignment(tp) && ts.isArrayLiteralExpression(tp.initializer)) pushIdentNames(ts, tp.initializer, out)
  }
  return out
}

const collectUses = (ts: TsModule, node: TsNode, tracked: ReadonlySet<string>): string[] => {
  const out: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n) && tracked.has(n.text)) {
      if (!isWriteTarget(ts, n)) out.push(n.text)
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return out
}

const hasAwaitIn = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || ts.isFunctionLike(n)) return
    if (ts.isAwaitExpression(n)) found = true
    else ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

const isReleaseOp = (op: CfgOp): op is { readonly kind: "release"; readonly name: string; readonly line: number } => op.kind === "release"
const isLoopStmt = (ts: TsModule, s: TsStatement): s is import("typescript").IterationStatement => {
  const k = s.kind
  return (
    k === ts.SyntaxKind.ForStatement ||
    k === ts.SyntaxKind.ForOfStatement ||
    k === ts.SyntaxKind.ForInStatement ||
    k === ts.SyntaxKind.WhileStatement ||
    k === ts.SyntaxKind.DoStatement
  )
}
const isWriteTarget = (ts: TsModule, n: TsNode): boolean => {
  if (ts.isVariableDeclaration(n.parent)) return n.parent.name === n
  return ts.isBinaryExpression(n.parent) && n.parent.left === n && n.parent.operatorToken.kind === ts.SyntaxKind.EqualsToken
}

const buildCfg = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  helperReleases: ReadonlyMap<string, number>,
  inUseEffect: boolean,
  hasGltfImport = false,
  inPlaywrightEval = false,
  gltfDocVars: ReadonlySet<string> = new Set(),
  gpuDeviceVars: ReadonlySet<string> = new Set()
): CfgGraph => {
  const nodes: CfgNode[] = []
  const resources = new Map<string, ResourceMeta>()
  const detachNodes = new Map<string, { readonly nodeId: number; readonly line: number }>()
  const trackedTransfers = new Set<string>()
  const addNode = (line: number, label: string, ops: CfgOp[] = []): number => {
    const id = nodes.length
    nodes.push({ id, line, label, ops, succs: [] })
    return id
  }
  const addEdge = (from: number, to: number, kind: EdgeKind = "seq"): void => {
    if (!nodes[from]!.succs.some((e) => e.to === to && e.kind === kind)) nodes[from]!.succs.push({ to, kind })
  }
  const linkAll = (prev: readonly number[], to: number, kind: EdgeKind = "seq"): void => prev.forEach((p) => addEdge(p, to, kind))
  const toStmts = (s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])
  const entryId = addNode(1, "entry")
  const exitId = addNode(0, "exit")
  const emitTransfers = (expr: TsExpression, line: number, ops: CfgOp[]): boolean => {
    const list = ts.isCallExpression(expr) ? extractTransferList(ts, sf, expr) : []
    list.forEach((name) => {
      ops.push({ kind: "use", name, line }, { kind: "detach", name, line })
      trackedTransfers.add(name)
    })
    return list.length > 0
  }
  const indexOne = (id: number, op: CfgOp): void => {
    if (op.kind === "acquire") resources.set(op.name, { kind: op.resourceKind, line: op.line, nodeId: id })
    if (op.kind === "derive") resources.set(op.name, { kind: "mediaTrack", line: op.line, nodeId: id, derivedFrom: op.from })
    if (op.kind === "detach") detachNodes.set(op.name, { nodeId: id, line: op.line })
  }
  const indexNodeOps = (id: number, ops: readonly CfgOp[]): void => ops.forEach((op) => indexOne(id, op))
  const lowerBlock = (list: readonly TsStatement[], prev: number[], throwTo: number, retTo: number): number[] =>
    list.reduce((cur, st) => (cur.length === 0 ? cur : lowerStmt(st, cur, throwTo, retTo)), prev)
  const lowerDecl = (d: import("typescript").VariableDeclaration, line: number, ops: CfgOp[]): { label?: string; hasThrow: boolean } => {
    if (!ts.isIdentifier(d.name) || !d.initializer) return { hasThrow: false }
    const name = d.name.text
    const kind = detectAcquire(ts, sf, d.initializer, hasGltfImport, gltfDocVars, gpuDeviceVars)
    if (kind !== undefined) {
      if (inPlaywrightEval && kind === "observer" && d.initializer.getText(sf).includes(`${name}.disconnect`)) return { hasThrow: false }
      ops.push({ kind: "acquire", name, resourceKind: kind, line })
      return { label: `L${line} acquire(${name})`, hasThrow: false }
    }
    const src = isDerivedTracks(ts, d.initializer)
    if (src !== undefined && resources.has(src)) {
      ops.push({ kind: "derive", name, from: src, line })
      return { hasThrow: false }
    }
    if (emitTransfers(d.initializer, line, ops)) return { hasThrow: false }
    collectUses(ts, d.initializer, trackedTransfers).forEach((u) => ops.push({ kind: "use", name: u, line }))
    collectReleasedVars(ts, sf, d.initializer, helperReleases).forEach((r) => {
      if (resources.get(r)?.kind === "observer") ops.push({ kind: "release", name: r, line })
    })
    addEscapedCollectionArgs(ts, d.initializer, resources, line, ops)
    if (ts.isNewExpression(d.initializer) && BUFFER_CTORS.has(d.initializer.expression.getText(sf))) trackedTransfers.add(name)
    const isAwait = ts.isAwaitExpression(d.initializer)
    if (isAwait) ops.push({ kind: "may-throw", line })
    return { hasThrow: isAwait }
  }
  const lowerVarStmt = (stmt: import("typescript").VariableStatement, cur: number[], throwTo: number): number[] => {
    const line = lineOf(sf, stmt)
    const ops: CfgOp[] = []
    let label = `L${line} decl`
    let hasThrow = false
    for (const d of stmt.declarationList.declarations) {
      const r = lowerDecl(d, line, ops)
      if (r.label !== undefined) label = r.label
      hasThrow = hasThrow || r.hasThrow
    }
    const id = addNode(line, label, ops)
    indexNodeOps(id, ops)
    linkAll(cur, id)
    if (hasThrow) addEdge(id, throwTo, "throw")
    return [id]
  }
  const lowerExprStmt = (stmt: import("typescript").ExpressionStatement, cur: number[], throwTo: number): number[] => {
    const line = lineOf(sf, stmt)
    const ops: CfgOp[] = []
    const expr = stmt.expression
    if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(expr.left)) {
      collectUses(ts, expr.right, trackedTransfers).forEach((u) => ops.push({ kind: "use", name: u, line }))
      ops.push({ kind: "reinit", name: expr.left.text, line })
    } else if (
      ts.isBinaryExpression(expr) &&
      expr.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
      ts.isPropertyAccessExpression(expr.left) &&
      ts.isIdentifier(expr.right) &&
      resources.has(expr.right.text)
    ) {
      ops.push({ kind: "escape", name: expr.right.text, line })
    } else if (!emitTransfers(expr, line, ops)) collectUses(ts, expr, trackedTransfers).forEach((u) => ops.push({ kind: "use", name: u, line }))
    addEscapedCollectionArgs(ts, expr, resources, line, ops)
    collectReleasedVars(ts, sf, expr, helperReleases).forEach((r) => ops.push({ kind: "release", name: r, line }))
    const rels = ops.filter(isReleaseOp).map((o) => o.name)
    const hasThrow = hasAwaitIn(ts, expr)
    if (hasThrow) ops.push({ kind: "may-throw", line })
    const id = addNode(line, rels.length > 0 ? `L${line} release(${rels.join(",")})` : `L${line} expr`, ops)
    indexNodeOps(id, ops)
    linkAll(cur, id)
    if (hasThrow) addEdge(id, throwTo, "throw")
    return [id]
  }
  const lowerTryStmt = (stmt: import("typescript").TryStatement, cur: number[], outerThrow: number, outerRet: number): number[] => {
    const finId = stmt.finallyBlock ? addNode(lineOf(sf, stmt.finallyBlock), `L${lineOf(sf, stmt.finallyBlock)} finally`) : undefined
    const catchId = stmt.catchClause ? addNode(lineOf(sf, stmt.catchClause), `L${lineOf(sf, stmt.catchClause)} catch`) : undefined
    const afterTry = [...lowerBlock(stmt.tryBlock.statements, cur, catchId ?? finId ?? outerThrow, finId ?? outerRet)]
    if (catchId !== undefined && stmt.catchClause !== undefined) afterTry.push(...lowerBlock(stmt.catchClause.block.statements, [catchId], finId ?? outerThrow, finId ?? outerRet))
    if (finId === undefined || stmt.finallyBlock === undefined) return afterTry
    linkAll(afterTry, finId)
    const finExits = lowerBlock(stmt.finallyBlock.statements, [finId], outerThrow, outerRet)
    if (nodes[finId]!.succs.length === 0) addEdge(finId, outerThrow, "throw")
    return finExits
  }
  const lowerReturnStmt = (stmt: import("typescript").ReturnStatement, cur: number[], retTo: number): number[] => {
    const line = lineOf(sf, stmt)
    const ops: CfgOp[] = []
    const expr = stmt.expression
    if (expr && ts.isIdentifier(expr) && resources.has(expr.text)) ops.push({ kind: "escape", name: expr.text, line })
    else if (expr && (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)))
      ops.push({ kind: "cleanup", vars: [...collectReleasedVars(ts, sf, expr.body, helperReleases)], line })
    else if (expr) {
      collectUses(ts, expr, trackedTransfers).forEach((u) => ops.push({ kind: "use", name: u, line }))
      const escaped = new Set<string>()
      const walkEscape = (n: TsNode, inClosure: boolean): void => {
        if (ts.isIdentifier(n) && resources.has(n.text) && !escaped.has(n.text)) {
          const p = n.parent
          const isPropRead = p !== undefined && ts.isPropertyAccessExpression(p) && p.expression === n
          if (inClosure || !isPropRead) {
            escaped.add(n.text)
            ops.push({ kind: "escape", name: n.text, line })
          }
          return
        }
        const nextClosure = inClosure || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)
        ts.forEachChild(n, (c) => walkEscape(c, nextClosure))
      }
      walkEscape(expr, false)
    }
    const id = addNode(line, `L${line} return`, ops)
    linkAll(cur, id)
    addEdge(id, retTo, "return")
    return []
  }
  const lowerStmt = (stmt: TsStatement, cur: number[], throwTo: number, retTo: number): number[] => {
    const line = lineOf(sf, stmt)
    if (ts.isVariableStatement(stmt)) return lowerVarStmt(stmt, cur, throwTo)
    if (ts.isExpressionStatement(stmt)) return lowerExprStmt(stmt, cur, throwTo)
    if (ts.isTryStatement(stmt)) return lowerTryStmt(stmt, cur, throwTo, retTo)
    if (ts.isIfStatement(stmt)) {
      const condId = addNode(
        line,
        `L${line} if`,
        collectUses(ts, stmt.expression, trackedTransfers).map((name): CfgOp => ({ kind: "use", name, line }))
      )
      linkAll(cur, condId)
      const negatedVar =
        ts.isPrefixUnaryExpression(stmt.expression) &&
        stmt.expression.operator === ts.SyntaxKind.ExclamationToken &&
        ts.isIdentifier(stmt.expression.operand) &&
        resources.has(stmt.expression.operand.text)
          ? stmt.expression.operand.text
          : undefined
      const thenEntry = negatedVar !== undefined ? addNode(line, `L${line} unacquired(${negatedVar})`, [{ kind: "escape", name: negatedVar, line }]) : condId
      if (thenEntry !== condId) addEdge(condId, thenEntry, "seq")
      return [
        ...lowerBlock(toStmts(stmt.thenStatement), [thenEntry], throwTo, retTo),
        ...(stmt.elseStatement ? lowerBlock(toStmts(stmt.elseStatement), [condId], throwTo, retTo) : [condId]),
      ]
    }
    if (isLoopStmt(ts, stmt)) {
      const headId = addNode(line, `L${line} loop`)
      linkAll(cur, headId)
      linkAll(lowerBlock(toStmts(stmt.statement), [headId], throwTo, retTo), headId, "back")
      return [headId]
    }
    if (ts.isReturnStatement(stmt)) return lowerReturnStmt(stmt, cur, retTo)
    if (ts.isThrowStatement(stmt)) {
      const id = addNode(line, `L${line} throw`, [{ kind: "may-throw", line }])
      linkAll(cur, id)
      addEdge(id, throwTo, "throw")
      return []
    }
    return ts.isBlock(stmt) ? lowerBlock(stmt.statements, cur, throwTo, retTo) : cur
  }
  linkAll(lowerBlock(stmts, [entryId], exitId, exitId), exitId)
  return { nodes, entryId, exitId, resources, detachNodes, inUseEffect }
}

const isUseEffectCall = (ts: TsModule, n: TsNode): n is import("typescript").CallExpression =>
  ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "useEffect" && n.arguments[0] !== undefined

/** Verify browser resource typestate via Bayleaf Dafny CFG lowering, Transferable detach checks, and 2-thread SAB interleaving. */
export const verifyResourceTypestate = async (input: ResourceTypestateInput): Promise<ResourceTypestateReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "module.ts"
  const sf = input.sourceFile ?? parseSourceFile(ts, fileName, input.source)
  const findings: ResourceTypestateFinding[] = []
  const helperReleases = collectHelperReleases(ts, sf)
  const isWorker = input.isWorker ?? (/worker/i.test(fileName) || /\b(?:DedicatedWorkerGlobalScope|importScripts)\b/.test(input.source))
  const hasGltfImport = GLTF_IMPORT_RE.test(input.source)
  const isBrowserTarget = !NON_BROWSER_PATH_RE.test(fileName) && !NODE_BUN_IMPORT_RE.test(input.source)
  const { gltfDocs, gpuDevices } = collectVarKinds(ts, sf, hasGltfImport)
  const cfgs: CfgGraph[] = []
  const visit = (n: TsNode): void => {
    if (isUseEffectCall(ts, n)) {
      const cb = n.arguments[0]!
      if ((ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) && ts.isBlock(cb.body)) {
        cfgs.push(buildCfg(ts, sf, cb.body.statements, helperReleases, true, hasGltfImport, false, gltfDocs, gpuDevices))
        return
      }
    }
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) && n.body && ts.isBlock(n.body)) {
      cfgs.push(buildCfg(ts, sf, n.body.statements, helperReleases, false, hasGltfImport, isPlaywrightEvaluateArg(ts, n), gltfDocs, gpuDevices))
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  const sabSites = collectSabSites(ts, sf, isWorker, isBrowserTarget, findings)
  const solved = await solveResourceObligations(cfgs, sabSites, findings, {
    ...(input.bayleafPath !== undefined ? { bayleafPath: input.bayleafPath } : {}),
    ...(input.z3Path !== undefined ? { z3Path: input.z3Path } : {}),
    ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
    ...(input.cache !== undefined ? { cache: input.cache } : {}),
    ...(input.signal !== undefined ? { signal: input.signal } : {}),
  })
  const proofLevel: ProofLevel = solved.solverRan && !solved.usedFallback ? "smt-proved" : "static-ir-proved"
  return { ok: findings.every((f) => f.severity !== "error"), proofLevel, findings, receipts: solved.receipts, trustBoundary: TRUST_BOUNDARY }
}
