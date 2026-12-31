// CFG fixed-point resource typestate verifier over {Uninit, Live, Released, Detached, Leaked}, Transferables, and SharedArrayBuffer JSMM.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../hir"
import {
  analyzeCfgFindings,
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
    reason: "Intra-module CFG fixed-point typestate tracks local bindings, branches, loops, try/catch/finally, derived tracks, and helper summaries.",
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
const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const detectAcquire = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): ResourceKind | undefined => {
  const inner = ts.isAwaitExpression(expr) ? expr.expression : expr
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const kind = CALL_ACQUIRE[inner.expression.name.text]
    const isObjUrl = inner.expression.name.text !== "createObjectURL" || inner.expression.expression.getText(sf) === "URL"
    return isObjUrl ? kind : undefined
  }
  return ts.isNewExpression(inner) ? CTOR_ACQUIRE[inner.expression.getText(sf)] : undefined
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
const isLoopStmt = (ts: TsModule, s: TsStatement): s is import("typescript").IterationStatement =>
  new Set([ts.SyntaxKind.ForStatement, ts.SyntaxKind.ForOfStatement, ts.SyntaxKind.ForInStatement, ts.SyntaxKind.WhileStatement, ts.SyntaxKind.DoStatement]).has(s.kind)
const isWriteTarget = (ts: TsModule, n: TsNode): boolean => {
  if (ts.isVariableDeclaration(n.parent)) return n.parent.name === n
  return ts.isBinaryExpression(n.parent) && n.parent.left === n && n.parent.operatorToken.kind === ts.SyntaxKind.EqualsToken
}

const buildCfg = (ts: TsModule, sf: TsSourceFile, stmts: readonly TsStatement[], helperReleases: ReadonlyMap<string, number>, inUseEffect: boolean): CfgGraph => {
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
    const kind = detectAcquire(ts, sf, d.initializer)
    if (kind !== undefined) {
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
    } else if (!emitTransfers(expr, line, ops)) collectUses(ts, expr, trackedTransfers).forEach((u) => ops.push({ kind: "use", name: u, line }))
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
      // Returning `res ? helper(res, ...) : fallback` or `return helper(res)` transfers ownership to the callee.
      const checkOwnershipTransfer = (e: TsExpression): void => {
        if (ts.isConditionalExpression(e)) {
          checkOwnershipTransfer(e.whenTrue)
          checkOwnershipTransfer(e.whenFalse)
          return
        }
        if (ts.isCallExpression(e)) {
          for (const arg of e.arguments) {
            if (ts.isIdentifier(arg) && resources.has(arg.text)) ops.push({ kind: "escape", name: arg.text, line })
          }
        }
      }
      checkOwnershipTransfer(expr)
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

const checkSabRules = (ts: TsModule, sf: TsSourceFile, isWorker: boolean, findings: ResourceTypestateFinding[]): void => {
  const sabVars = new Set<string>()
  const sharedViews = new Set<string>()
  const atomicViews = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && ts.isNewExpression(n.initializer)) {
      const ctor = n.initializer.expression.getText(sf)
      const firstArg = n.initializer.arguments?.[0]
      if (ctor === "SharedArrayBuffer") sabVars.add(n.name.text)
      else if (firstArg && ts.isIdentifier(firstArg) && sabVars.has(firstArg.text)) sharedViews.add(n.name.text)
    }
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && n.type?.getText(sf).includes("SharedArrayBuffer")) sabVars.add(n.name.text)
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.expression.getText(sf) === "Atomics") {
      if (n.expression.name.text === "wait" && !isWorker)
        findings.push({
          code: "sab-wait-on-main-thread",
          severity: "error",
          line: lineOf(sf, n),
          resource: "Atomics.wait",
          message: `Atomics.wait() called on main thread at line ${lineOf(sf, n)} always throws TypeError.`,
        })
      if (n.arguments[0] && ts.isIdentifier(n.arguments[0])) atomicViews.add(n.arguments[0].text)
    }
    ts.forEachChild(n, visit)
  }
  const checkWrite = (n: TsNode): void => {
    if (ts.isBinaryExpression(n) && isAssignKind(ts, n.operatorToken.kind) && ts.isElementAccessExpression(n.left) && ts.isIdentifier(n.left.expression)) {
      const target = n.left.expression.text
      if (sharedViews.has(target) || atomicViews.has(target))
        findings.push({
          code: "sab-non-atomic-shared-write",
          severity: "error",
          line: lineOf(sf, n),
          resource: target,
          message: `Non-atomic write to shared buffer view '${target}' at line ${lineOf(sf, n)} races with Atomics operations.`,
        })
    }
    ts.forEachChild(n, checkWrite)
  }
  visit(sf)
  checkWrite(sf)
}

const isUseEffectCall = (ts: TsModule, n: TsNode): n is import("typescript").CallExpression =>
  ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "useEffect" && n.arguments[0] !== undefined
const isAssignKind = (ts: TsModule, k: import("typescript").SyntaxKind): boolean =>
  new Set([ts.SyntaxKind.EqualsToken, ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.MinusEqualsToken]).has(k)

/** Verify browser resource typestate via CFG fixed-point dataflow, Transferable detach ownership, and SharedArrayBuffer rules. */
export const verifyResourceTypestate = async (input: ResourceTypestateInput): Promise<ResourceTypestateReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "module.ts"
  const sf = input.sourceFile ?? ts.createSourceFile(fileName, input.source, ts.ScriptTarget.ES2024, true, fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const findings: ResourceTypestateFinding[] = []
  const helperReleases = collectHelperReleases(ts, sf)
  const isWorker = input.isWorker ?? (/worker/i.test(fileName) || /\b(?:DedicatedWorkerGlobalScope|importScripts)\b/.test(input.source))
  const visit = (n: TsNode): void => {
    if (isUseEffectCall(ts, n)) {
      const cb = n.arguments[0]!
      if ((ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) && ts.isBlock(cb.body)) {
        analyzeCfgFindings(buildCfg(ts, sf, cb.body.statements, helperReleases, true), findings)
        return
      }
    }
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) && n.body && ts.isBlock(n.body)) {
      analyzeCfgFindings(buildCfg(ts, sf, n.body.statements, helperReleases, false), findings)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  checkSabRules(ts, sf, isWorker, findings)
  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: "static-ir-proved", findings, receipts: [], trustBoundary: TRUST_BOUNDARY }
}
