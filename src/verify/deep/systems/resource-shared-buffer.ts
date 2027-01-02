import { forEachChildAsync } from "../../../lang/ts/async"
import { lineOf, unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../../ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../../ts-dataflow"
import type { ReceiptFinding } from "../../../receipt"
import { missingSystemEvidence } from "./evidence"
import { knownGlobal, owningFunction } from "./financial-model"
import type { ResourceTypestateFinding, ResourceTypestateInput } from "./resource-types"

export type ResolveWorkerSource = (specifier: string, importer?: string) => { readonly fileName: string; readonly source: string } | undefined

type Symbol = import("../../../lang/ts").Symbol
type Fn = import("../../../lang/ts").FunctionLikeDeclaration
type Access = {
  readonly at: TsNode
  readonly buffer: string
  readonly lo: number
  readonly hi: number
  readonly write: boolean
  readonly atomic: boolean
}
type View = { readonly buffer: string; readonly offset: number; readonly bytes: number }

const BYTES: Readonly<Record<string, number>> = {
  Int8Array: 1,
  Uint8Array: 1,
  Uint8ClampedArray: 1,
  Int16Array: 2,
  Uint16Array: 2,
  Int32Array: 4,
  Uint32Array: 4,
  Float32Array: 4,
  Float64Array: 8,
  BigInt64Array: 8,
  BigUint64Array: 8,
}
const ATOMIC_WRITE = new Set(["store", "add", "sub", "and", "or", "xor", "exchange", "compareExchange"])

const constantInt = (prog: DataflowProgram, raw: TsExpression | undefined): number | undefined => {
  const expr = raw && unwrapExpr(prog.ts, raw)
  if (!expr || !prog.ts.isNumericLiteral(expr)) return undefined
  const n = Number(expr.text)
  return Number.isSafeInteger(n) && n >= 0 ? n : undefined
}

const isSimplePath = (prog: DataflowProgram, at: TsNode): boolean => {
  const { ts } = prog
  const scope = owningFunction(prog, at)
  for (let node = at; node.parent && node.parent !== scope; node = node.parent) {
    const p = node.parent
    if (
      ts.isIfStatement(p) ||
      ts.isConditionalExpression(p) ||
      ts.isSwitchStatement(p) ||
      ts.isTryStatement(p) ||
      ts.isForStatement(p) ||
      ts.isForOfStatement(p) ||
      ts.isForInStatement(p) ||
      ts.isWhileStatement(p) ||
      ts.isDoStatement(p) ||
      (ts.isBinaryExpression(p) && ["&&", "||", "??"].includes(p.operatorToken.getText()))
    )
      return false
    if (
      ts.isBlock(p) &&
      p.statements
        .slice(0, p.statements.indexOf(node as import("../../../lang/ts").Statement))
        .some((stmt) => ts.isIfStatement(stmt) || ts.isSwitchStatement(stmt) || ts.isThrowStatement(stmt) || ts.isReturnStatement(stmt))
    )
      return false
  }
  return true
}

const walk = async (prog: DataflowProgram, n: TsNode, f: (node: TsNode) => Promise<unknown>): Promise<void> => {
  await f(n)
  await forEachChildAsync(n, async (c) => await walk(prog, c, f))
}

const workerListener = async (prog: DataflowProgram, n: TsNode): Promise<Fn | undefined> => {
  const { ts } = prog
  const callback = (node: TsNode | undefined) => (node && (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) ? node : undefined)
  if (
    ts.isBinaryExpression(n) &&
    n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
    ts.isPropertyAccessExpression(n.left) &&
    n.left.name.text === "onmessage" &&
    ts.isIdentifier(n.left.expression) &&
    (await knownGlobal(prog, n.left.expression, "self"))
  )
    return callback(n.right)
  if (
    ts.isCallExpression(n) &&
    ts.isPropertyAccessExpression(n.expression) &&
    n.expression.name.text === "addEventListener" &&
    ts.isIdentifier(n.expression.expression) &&
    (await knownGlobal(prog, n.expression.expression, "self")) &&
    n.arguments[0] &&
    ts.isStringLiteral(n.arguments[0]) &&
    n.arguments[0].text === "message"
  )
    return callback(n.arguments[1])
  return undefined
}

const analyzeAccesses = async (prog: DataflowProgram, sf: TsSourceFile, event?: { readonly key: string; readonly parameter: Symbol; readonly fn: Fn }) => {
  const { ts } = prog
  const buffers = new Map<Symbol, string>()
  const allocationLengths = new Map<string, number | undefined>()
  const views = new Map<Symbol, View>()
  const accesses: Access[] = []
  const opaque = new Set<TsNode>()
  const buffer = async (raw: TsExpression): Promise<string | undefined> => {
    const expr = unwrapExpr(ts, raw)
    if (ts.isIdentifier(expr)) return buffers.get((await prog.symbolOf(expr))!)
    if (event && ts.isPropertyAccessExpression(expr)) {
      if (!event.key && expr.name.text === "data" && (await prog.symbolOf(expr.expression)) === event.parameter) return "worker-buffer"
      if (
        event.key === expr.name.text &&
        ts.isPropertyAccessExpression(expr.expression) &&
        expr.expression.name.text === "data" &&
        (await prog.symbolOf(expr.expression.expression)) === event.parameter
      )
        return "worker-buffer"
    }
    return undefined
  }
  const getView = async (n: TsExpression): Promise<View | undefined> => (ts.isIdentifier(n) ? views.get((await prog.symbolOf(n))!) : undefined)
  const access = (at: TsNode, target: View | undefined, element: TsExpression | undefined, atomic: boolean, write: boolean): void => {
    if (!target) return
    const idx = constantInt(prog, element)
    if (idx === undefined || !isSimplePath(prog, at)) {
      opaque.add(at)
      return
    }
    const lo = target.offset + idx * target.bytes
    if (!Number.isSafeInteger(lo)) {
      opaque.add(at)
      return
    }
    accesses.push({ at, buffer: target.buffer, lo, hi: lo + target.bytes, atomic, write })
  }
  await walk(prog, event?.fn.body ?? sf, async (n) => {
    if (event && owningFunction(prog, n) !== event.fn) return
    if (ts.isVariableDeclaration(n) && n.initializer && ts.isIdentifier(n.name) && (n.parent.flags & ts.NodeFlags.Const) !== 0) {
      const sym = await prog.symbolOf(n.name)
      if (!sym) return
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isNewExpression(init) && ts.isIdentifier(init.expression) && (await knownGlobal(prog, init.expression, init.expression.text))) {
        const ctor = init.expression.text
        if (ctor === "SharedArrayBuffer") {
          const id = `buffer@${init.getStart(sf)}`
          buffers.set(sym, id)
          allocationLengths.set(id, constantInt(prog, init.arguments?.[0]))
        } else if (Object.hasOwn(BYTES, ctor) && init.arguments?.[0]) {
          const backing = await buffer(init.arguments[0])
          const bytes = BYTES[ctor]!
          const offset = init.arguments[1] ? constantInt(prog, init.arguments[1]) : 0
          if (backing && offset !== undefined && offset % bytes === 0 && init.arguments.length <= 2) views.set(sym, { buffer: backing, offset, bytes })
          else if (backing) opaque.add(n)
        }
      }
      const existing = await buffer(init)
      if (existing) buffers.set(sym, existing)
      const alias = await getView(init)
      if (alias) views.set(sym, alias)
    }
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      ts.isIdentifier(n.expression.expression) &&
      (await knownGlobal(prog, n.expression.expression, "Atomics")) &&
      n.arguments[0] &&
      (ATOMIC_WRITE.has(n.expression.name.text) || n.expression.name.text === "load" || n.expression.name.text === "wait")
    )
      access(n, await getView(n.arguments[0]), n.arguments[1], true, ATOMIC_WRITE.has(n.expression.name.text))
    if (ts.isElementAccessExpression(n)) {
      const parent = n.parent
      const write =
        (ts.isBinaryExpression(parent) &&
          parent.left === n &&
          parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
          parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
        ((ts.isPostfixUnaryExpression(parent) || ts.isPrefixUnaryExpression(parent)) &&
          (parent.operator === ts.SyntaxKind.PlusPlusToken || parent.operator === ts.SyntaxKind.MinusMinusToken))
      access(n, await getView(n.expression), n.argumentExpression, false, write)
    }
  })
  return { accesses, buffer, allocationLengths, opaque }
}

export const checkSharedBufferAccesses = async (
  prog: DataflowProgram,
  sf: TsSourceFile,
  options: {
    readonly fileName: string
    readonly input: ResourceTypestateInput
    readonly findings: ResourceTypestateFinding[]
    readonly incomplete: ReceiptFinding[]
  }
): Promise<boolean> => {
  const { ts } = prog
  const { input, fileName, findings, incomplete } = options
  const noModel = (at: TsNode, code: "sab-wait-on-main-thread" | "sab-non-atomic-shared-write", reason: string): void => {
    const item = missingSystemEvidence(fileName, lineOf(sf, at), code, reason)
    if (!incomplete.some((p) => p.location === item.location && p.code === item.code && p.message === item.message)) incomplete.push(item)
  }
  const local = await analyzeAccesses(prog, sf)
  const workers = new Map<Symbol, string | undefined>()
  let checked = false
  await walk(prog, sf, async (n) => {
    if (input.signal?.aborted) return
    if (
      ts.isVariableDeclaration(n) &&
      n.initializer &&
      ts.isIdentifier(n.name) &&
      ts.isNewExpression(n.initializer) &&
      ts.isIdentifier(n.initializer.expression) &&
      (await knownGlobal(prog, n.initializer.expression, "Worker"))
    ) {
      const arg = n.initializer.arguments?.[0]
      const scoped =
        arg &&
        ts.isNewExpression(arg) &&
        ts.isIdentifier(arg.expression) &&
        (await knownGlobal(prog, arg.expression, "URL")) &&
        arg.arguments?.[1] &&
        arg.arguments[1].getText(sf) === "import.meta.url"
          ? arg.arguments[0]
          : undefined
      const symbol = await prog.symbolOf(n.name)
      if (symbol) workers.set(symbol, scoped && ts.isStringLiteral(scoped) && /^\.\.?\//.test(scoped.text) ? scoped.text : undefined)
    }
    if (!ts.isCallExpression(n) || !ts.isPropertyAccessExpression(n.expression) || !ts.isIdentifier(n.expression.expression)) return
    const receiver = n.expression.expression
    if (n.expression.name.text === "wait" && (await knownGlobal(prog, receiver, "Atomics"))) {
      const inWorker = input.isWorker ?? /(?:^|[/.-])worker\.[cm]?[jt]s$/i.test(fileName)
      checked = true
      if (!inWorker && isSimplePath(prog, n))
        findings.push({
          code: "sab-wait-on-main-thread",
          severity: "error",
          level: "model-checked",
          line: lineOf(sf, n),
          resource: "Atomics.wait",
          message: "Browser main-thread execution reaches Atomics.wait, which cannot block on this thread.",
          counterexample: `Main thread invokes Atomics.wait at line ${lineOf(sf, n)} and receives TypeError.`,
        })
      else if (!inWorker) noModel(n, "sab-wait-on-main-thread", "Cannot establish reachability of Atomics.wait through the surrounding control flow.")
    }
    if (n.expression.name.text !== "postMessage" || !n.arguments[0]) return
    const sym = await prog.symbolOf(receiver)
    if (!sym || !workers.has(sym)) return
    const publications = new Map<string, string>()
    const msg = unwrapExpr(ts, n.arguments[0])
    const direct = await local.buffer(msg)
    if (direct) publications.set("", direct)
    if (ts.isObjectLiteralExpression(msg))
      for (const p of msg.properties) {
        if (!ts.isPropertyAssignment(p) || (!ts.isIdentifier(p.name) && !ts.isStringLiteral(p.name))) continue
        const backing = await local.buffer(p.initializer)
        if (backing) publications.set(p.name.text, backing)
      }
    if (publications.size === 0) return
    const spec = workers.get(sym)
    const partner = spec ? input.resolveWorkerSource?.(spec, fileName) : undefined
    if (!partner || !isSimplePath(prog, n)) {
      noModel(n, "sab-non-atomic-shared-write", "Cannot resolve a reachable worker module and both actors' accesses to the published SharedArrayBuffer.")
      return
    }
    const worker = await createDataflowProgram(ts, [{ path: partner.fileName, code: partner.source }])
    const workerFile = worker.getSourceFile(partner.fileName)
    if (!workerFile) return
    const listeners: Fn[] = []
    await walk(worker, workerFile, async (node) => {
      const listener = await workerListener(worker, node)
      if (listener) listeners.push(listener)
    })
    if (listeners.length === 0) {
      noModel(n, "sab-non-atomic-shared-write", `No supported dedicated-worker message handler found in ${partner.fileName}.`)
      return
    }
    for (const [key, backing] of publications)
      for (const handler of listeners) {
        const first = handler.parameters[0]
        const parameter = first && ts.isIdentifier(first.name) ? await worker.symbolOf(first.name) : undefined
        const length = local.allocationLengths.get(backing)
        if (!parameter || length === undefined) {
          noModel(n, "sab-non-atomic-shared-write", "Worker message binding or shared allocation length could not be resolved.")
          continue
        }
        const remote = await analyzeAccesses(worker, workerFile, { key, parameter, fn: handler })
        const candidates = local.accesses.filter(
          (a) => a.buffer === backing && a.at.getStart(sf) >= n.end && owningFunction(prog, a.at) === owningFunction(prog, n) && a.hi <= length
        )
        if (remote.opaque.size > 0 || local.opaque.size > 0) noModel(n, "sab-non-atomic-shared-write", "A shared access has a dynamic byte range or control-flow path.")
        checked = true
        for (const a of candidates)
          for (const b of remote.accesses) {
            if (b.hi > length || a.lo >= b.hi || b.lo >= a.hi || (a.atomic && b.atomic) || (!a.write && !b.write)) continue
            findings.push({
              code: "sab-non-atomic-shared-write",
              severity: "error",
              level: "model-checked",
              line: lineOf(sf, a.at),
              resource: "SharedArrayBuffer",
              message: `Main and worker accesses overlap on the published SharedArrayBuffer at bytes ${Math.max(a.lo, b.lo)}–${Math.min(a.hi, b.hi) - 1}.`,
              counterexample: `After postMessage at line ${lineOf(sf, n)}, main access at line ${lineOf(sf, a.at)} is unordered with ${partner.fileName}:${lineOf(workerFile, b.at)}; at least one access writes and at least one is non-atomic.`,
            })
          }
      }
  })
  return checked
}
