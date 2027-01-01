import { syntaxErrorsOf } from "../../../lang/ts"
import { parseSource } from "../../../lang/ts/client"
import { webError } from "./model"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { BrowserPromise, JavaScriptThrow, Native, RecordValue, asPrimitive, type Value } from "../nav/values"
import { isCallable } from "../nav/vm"
import type { BrowserContext } from "../nav/values"
import type { PolicyHost } from "./host"
import type { ActivationApi } from "./options"

export const record = (type: string, fields: Readonly<Record<string, Value>>): RecordValue => {
  const result = new RecordValue(type)
  for (const [key, value] of Object.entries(fields)) result.fields.set(key, value)
  return result
}

export const requiresNew = (host: PolicyHost, node: Node): void => {
  if (!host.vm.ts.isNewExpression(node)) throw webError("TypeError")
}

const timerDelay = (value: Value, node: Node): number => {
  if (typeof value === "bigint") throw webError("TypeError")
  const delay = Number(asPrimitive(value, node))
  if (!Number.isFinite(delay)) return 0
  if (Math.abs(delay) > 2_147_483_647) throw new Boundary("Timer truncation outside the signed 32-bit range is not modeled.", node)
  return Math.max(0, Math.trunc(delay))
}

/** Only effect-free expressions run here. Dynamic scripts with bindings or
 * external effects need the document or direct-eval lexical environment. */
const pureScript = async (host: PolicyHost, source: string, at: Node): Promise<Value> => {
  if (source.length > 8192) throw new Boundary("The dynamic script exceeds the source projection bound.", at)
  const { ts } = host.vm
  const file = await parseSource("policy-dynamic-script.js", source)
  if (syntaxErrorsOf(file).length) throw webError("SyntaxError")
  const arithmetic = new Set(["+", "-", "*", "/", "%", "**", "<", "<=", ">", ">=", "===", "!==", "&&", "||", "??", ","])
  const pure = (node: Node): boolean =>
    ts.isLiteralExpression(node) ||
    node.kind === ts.SyntaxKind.NullKeyword ||
    node.kind === ts.SyntaxKind.TrueKeyword ||
    node.kind === ts.SyntaxKind.FalseKeyword ||
    (ts.isPrefixUnaryExpression(node) && [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.ExclamationToken].includes(node.operator) && pure(node.operand)) ||
    (ts.isVoidExpression(node) && pure(node.expression)) ||
    (ts.isParenthesizedExpression(node) && pure(node.expression)) ||
    (ts.isConditionalExpression(node) && pure(node.condition) && pure(node.whenTrue) && pure(node.whenFalse)) ||
    (ts.isBinaryExpression(node) && arithmetic.has(node.operatorToken.getText()) && pure(node.left) && pure(node.right))
  let result: Value
  for (const stmt of file.statements) {
    if (ts.isEmptyStatement(stmt)) continue
    if (!ts.isExpressionStatement(stmt) || !pure(stmt.expression)) throw new Boundary("Executing this dynamic script needs a modeled lexical and host context.", at)
    result = await host.queue.synchronous(host.vm.eval(stmt.expression, host.vm.frame(file)), stmt)
  }
  return result
}

export class Runtime {
  private readonly timerDepth = new WeakMap<BrowserContext, number>()
  private readonly intervals = new Map<number, { handle: number; cancelled: boolean }>()
  private nextTimerId = 0
  private readonly pendingApi = new Map<BrowserPromise, { api: ActivationApi; node: Node }>()
  readonly promise: Native

  constructor(private readonly host: PolicyHost) {
    this.promise = new Native("Promise", async ([executor], node) => await this.newPromise(executor, node))
  }

  apiResult(allowed: boolean, error: string, api: ActivationApi, node: Node): BrowserPromise {
    const result = new BrowserPromise()
    const { queue, options, decisions } = this.host
    const configured = options.activation.apiCompletionDelayMs[api]
    if (configured === undefined) this.pendingApi.set(result, { api, node })
    else {
      const delay = configured[decisions.select(configured.length, "declared platform completion delay")]!
      queue.task("platform", delay, `${api} completion`, async () => {
        queue.settle(result, allowed ? undefined : record("DOMException", { name: error }), !allowed)
      })
    }
    return result
  }

  checkPendingApis(): void {
    for (const [promise, { api, node }] of this.pendingApi) {
      if (promise.waiters.length > 0) throw new Boundary(`Declare apiCompletionDelayMs for ${api} to model this continuation.`, node)
    }
  }

  private async newPromise(executor: Value, node: Node): Promise<BrowserPromise> {
    requiresNew(this.host, node)
    if (!isCallable(executor)) throw webError("TypeError")
    const promise = new BrowserPromise()
    let settled = false
    const finish = (value: Value, rejected: boolean): void => {
      if (settled) return
      settled = true
      this.host.queue.settle(promise, value, rejected)
    }
    try {
      await this.host.vm.invoke(
        executor,
        [
          new Native("Promise.resolve", async ([value]) => {
            finish(value, false)
            return undefined
          }),
          new Native("Promise.reject", async ([value]) => {
            finish(value, true)
            return undefined
          }),
        ],
        node
      )
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      finish(error.value, true)
    }
    return promise
  }

  promiseMethod(key: string): Value {
    if (key === "resolve")
      return new Native("Promise.resolve", async ([value], _node, self) => {
        if (self !== this.promise) throw webError("TypeError")
        return this.host.queue.fulfilled(value)
      })
    if (key === "reject")
      return new Native("Promise.reject", async ([value], _node, self) => {
        if (self !== this.promise) throw webError("TypeError")
        const promise = new BrowserPromise()
        this.host.queue.settle(promise, value, true)
        return promise
      })
    return undefined
  }

  async timer(key: string, [callback, rawDelay, ...args]: readonly Value[], node: Node): Promise<Value> {
    const { queue, vm, options, decisions, dom } = this.host
    if (key === "clearTimeout" || key === "clearInterval") {
      const timer = this.intervals.get(Number(asPrimitive(callback, node)))
      if (timer) {
        timer.cancelled = true
        queue.cancel(timer.handle)
        this.intervals.delete(Number(asPrimitive(callback, node)))
      }
      return undefined
    }
    if (key === "queueMicrotask") {
      if (!isCallable(callback)) throw webError("TypeError")
      queue.microtask(key, async () => {
        await vm.invoke(callback, [], node)
      })
      return undefined
    }
    const source = isCallable(callback) ? undefined : await dom.root.trusted.apply(callback, "Script", key, node)
    const configured = options.activation.timerSlackMs
    if (configured === undefined) throw new Boundary("Declare timerSlackMs to check after a scheduled timer task.", node)
    const job = { handle: 0, cancelled: false }
    const id = ++this.nextTimerId
    const requested = timerDelay(rawDelay, node)
    const repeat = key === "setInterval"
    const schedule = (depth: number): void => {
      const floor = depth > 6 ? 4 : 0
      const context = { ...queue.context }
      this.timerDepth.set(context, depth)
      const slack = configured[decisions.select(configured.length, "declared timer dispatch delay")]!
      job.handle = queue.task(
        "timer",
        Math.max(floor, requested) + slack,
        `${key} ${id}`,
        async () => {
          if (!repeat) this.intervals.delete(id)
          try {
            if (source !== undefined) {
              dom.root.trusted.compile(key, node)
              await pureScript(this.host, source, node)
            } else await vm.invoke(callback, args, node, dom.root.window)
          } finally {
            if (repeat && !job.cancelled) schedule(depth + 1)
          }
        },
        context
      )
    }
    this.intervals.set(id, job)
    schedule((this.timerDepth.get(queue.context) ?? 0) + 1)
    return id
  }

  async eval(value: Value, node: Node): Promise<Value> {
    if (typeof value !== "string" && !(value instanceof RecordValue && value.type === "TrustedScript")) return value
    return await pureScript(this.host, await this.host.dom.root.trusted.apply(value, "Script", "eval", node, true), node)
  }
}
