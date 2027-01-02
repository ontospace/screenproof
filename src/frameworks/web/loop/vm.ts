import type { Expression, Identifier, Node } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import { Opaque } from "../storage/model"
import { ambient, type Project } from "../storage/source"
import { Vm, type Frame, type HostHooks } from "../storage/vm"
import { Closure, Future, ListValue, RecordValue, isScalar, scalar, readsOf, truth, withReads, type Primitive, type Run, type Scope, type Value } from "../storage/values"
import { ClockNumber, clockBinary, evaluateBinary, normalizeTest, type TimedComparison } from "./clocks"
import { primitiveSignature } from "./fingerprint"
import { DRIFT, LoopOpaque, locationOf, siteOf, type Site, type TaskSource } from "./model"
import type { LoopSchedule } from "./schedule"

export interface Access {
  readonly ref: string
  readonly value: string
  readonly mode: "read" | "write"
  readonly site: Site
  readonly scope: string
  readonly source: TaskSource
  readonly queue: string
  readonly arbitration: string
  readonly task: string
  readonly order: number
}

interface LoopHostHooks extends HostHooks {
  exposed(name: string): Value | undefined
  assignGlobal(node: Identifier, value: Value): boolean
}

export class LoopVm extends Vm {
  readonly accesses: Access[] = []
  readonly clockChecks: TimedComparison[] = []
  readonly clockGaps: { readonly site: Site; readonly reason: string }[] = []
  private readonly objectKeys = new WeakMap<object, string>()
  private readonly scopeKeys = new WeakMap<Scope, string>()
  private readonly counts = new Map<string, number>()
  private readonly completedAccesses = new Map<string, number>()

  constructor(
    project: Project,
    readonly loop: LoopSchedule,
    readonly browser: LoopHostHooks,
    readonly inspectRace: boolean
  ) {
    super(project, loop, browser)
  }

  site(node: Node): Site {
    return siteOf(node, this.project.scriptUrls)
  }
  scalar(value: Primitive): Value {
    return scalar(value)
  }

  private allocate(kind: string, node?: Node): string {
    const job = this.loop.active?.key ?? "global"
    const site = node === undefined ? "" : locationOf(this.site(node))
    const root = JSON.stringify([job, kind, site])
    const next = (this.counts.get(root) ?? 0) + 1
    this.counts.set(root, next)
    return JSON.stringify([job, kind, site, next])
  }

  identify(object: object, key: string): void {
    if (!this.objectKeys.has(object)) this.objectKeys.set(object, key)
  }

  private bindingRef(scope: Scope, key: string): string | undefined {
    for (let cursor: Scope | undefined = scope; cursor !== undefined; cursor = cursor.parent) {
      if (!cursor.bindings.has(key)) continue
      const scopeKey = this.scopeKeys.get(cursor)
      return scopeKey === undefined ? undefined : "binding:" + JSON.stringify([scopeKey, key])
    }
    // An imported binding remains in its defining module's scope.
    for (const module of this.loop.active?.realm.modules.values() ?? []) {
      const origin = this.scopeKeys.get(module.scope)
      if (origin !== undefined && module.scope.bindings.has(key)) return "binding:" + JSON.stringify([origin, key])
    }
    return undefined
  }

  private format(value: Value): string | undefined {
    if (isScalar(value) && !value.weak) return JSON.stringify(primitiveSignature(value.raw))
    const object = this.objectKeys.get(value)
    return object === undefined || value instanceof ClockNumber ? undefined : JSON.stringify(["object", object])
  }

  access(mode: Access["mode"], ref: string | undefined, value: Value, node: Node): void {
    const active = this.loop.active
    if (!this.inspectRace || ref === undefined || active === undefined) return
    const signature = this.format(value)
    if (signature === undefined) return
    const site = this.site(node)
    const key = JSON.stringify([active.key, locationOf(site), ref, mode])
    const scope = `${key}#${(this.completedAccesses.get(key) ?? 0) + 1}`
    this.completedAccesses.set(key, (this.completedAccesses.get(key) ?? 0) + 1)
    const order = this.loop.mark(mode + " shared state", site, { ref, value: signature })
    const turn = this.loop.turnSource ?? active
    const arbitration = turn.parallel ? turn.queue + ":" + turn.key : turn.queue
    this.accesses.push({ mode, ref, site, value: signature, order, scope, task: active.key, source: active.source, queue: active.queue, arbitration })
  }

  override frame(realm: import("../storage/values").Realm, scope: Scope, thisValue?: Value, reads?: readonly number[]): Frame {
    if (!this.scopeKeys.has(scope)) this.scopeKeys.set(scope, this.allocate("frame"))
    return super.frame(realm, scope, thisValue, reads)
  }

  override scope(frame: Frame): Frame {
    const target = super.scope(frame)
    this.scopeKeys.set(target.scope, this.allocate("block"))
    return target
  }

  override async lookup(node: Identifier, frame: Frame, shorthand = false): Promise<Value> {
    const key = await this.key(node)
    const local = frame.scope.get(key)
    if (local === undefined && (await ambient(this.project.df, node))) {
      const host = this.browser.exposed(node.text)
      if (host !== undefined) return host
      if (frame.realm.global.properties.has(node.text)) return frame.realm.global.properties.get(node.text)!
    }
    const value = await super.lookup(node, frame, shorthand)
    if (local?.readonly !== true && !(value instanceof Closure)) this.access("read", this.bindingRef(frame.scope, key), value, node)
    return value
  }

  override async assign(node: Identifier, value: Value, frame: Frame): Promise<void> {
    if (frame.scope.get(await this.key(node)) === undefined && (await ambient(this.project.df, node)) && this.browser.assignGlobal(node, value)) return
    await super.assign(node, value, frame)
    this.access("write", this.bindingRef(frame.scope, await this.key(node)), value, node)
  }

  private objectRef(receiver: Value, key: string): string | undefined {
    if (!(receiver instanceof RecordValue) || (receiver.type !== "object" && receiver.type !== "array" && receiver.type !== "window")) return undefined
    const objectKey = this.objectKeys.get(receiver)
    return objectKey === undefined ? undefined : "property:" + JSON.stringify([objectKey, key])
  }

  override async *get(receiver: Value, key: string, node: Node, frame: Frame): Run {
    const value = yield* super.get(receiver, key, node, frame)
    this.access("read", this.objectRef(receiver, key), value, node)
    return value
  }

  override async *set(receiver: Value, key: string, value: Value, node: Node, frame: Frame): Run<void> {
    yield* super.set(receiver, key, value, node, frame)
    this.access("write", this.objectRef(receiver, key), value, node)
  }

  override async *invoke(target: Value, args: readonly Value[], receiver: Value, node: Node, frame: Frame): Run {
    const old = receiver instanceof ListValue ? [...receiver.elements] : undefined
    const before = this.loop.cause
    const savedSite = this.loop.callSite
    this.loop.callSite = this.site(node)
    let value: Value
    try {
      value = yield* super.invoke(target, args, receiver, node, frame)
      if (value instanceof Future) this.loop.record(value, this.loop.callSite)
    } finally {
      this.loop.callSite = savedSite
    }
    if (old !== undefined && receiver instanceof ListValue) {
      if (old.length !== receiver.elements.length) this.access("write", this.objectRef(receiver, "length"), scalar(receiver.elements.length), node)
      for (let index = 0; index < receiver.elements.length; index += 1) {
        if (receiver.elements[index] !== old[index]) this.access("write", this.objectRef(receiver, String(index)), receiver.elements[index]!, node)
      }
    }
    if (value instanceof RecordValue && !this.objectKeys.has(value) && this.loop.cause === before) this.identify(value, this.allocate("return value", node))
    return value
  }

  override branch(frame: Frame, value: Value): Frame {
    if (value instanceof ClockNumber) throw new LoopOpaque(this.loopNode(), "Clock truthiness in this statement requires a projected comparison.", DRIFT)
    return super.branch(frame, value)
  }

  loopNode(): Node {
    const active = this.loop.active?.realm.modules.values().next().value
    const source = active?.source ?? [...this.project.files].map((file) => this.project.df.getSourceFile(file)).find((file) => file !== undefined)
    if (source === undefined) throw new Error("A loop expression needs an available source anchor.")
    return source
  }

  override async *eval(expression: Expression, frame: Frame): Run {
    const { ts } = this
    const node = unwrapExpr(ts, expression)
    // Only the clock operators need a specialized lowering. The shared
    // evaluator runs all remaining statements and expressions.
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.getText()
      if (clockBinary(op)) return yield* evaluateBinary(this, node, frame)
      if (op === "&&" || op === "||") {
        this.loop.tick()
        const left = yield* this.eval(node.left, frame)
        const boolean = normalizeTest(this, left, node.left)
        const result = truth(boolean, node.left)
        return result === (op === "&&") ? withReads(yield* this.eval(node.right, this.branch(frame, boolean)), readsOf(boolean)) : left
      }
    }
    if (ts.isConditionalExpression(node)) {
      const condition = normalizeTest(this, yield* this.eval(node.condition, frame), node.condition)
      return withReads(yield* this.eval(truth(condition, node.condition) ? node.whenTrue : node.whenFalse, this.branch(frame, condition)), readsOf(condition))
    }
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      const condition = normalizeTest(this, yield* this.eval(node.operand, frame), node.operand)
      return scalar(!truth(condition, node.operand), readsOf(condition))
    }
    if (ts.isTypeOfExpression(node)) {
      const value = yield* this.eval(node.expression, frame)
      if (value instanceof ClockNumber) return scalar("number")
      if (isScalar(value)) return scalar(value.raw === null ? "object" : typeof value.raw, value.reads, value.weak)
      if (this.callable(value)) return scalar("function")
      if (value instanceof RecordValue) return scalar("object")
      throw new Opaque(node, "The typeof operand is unresolved.")
    }
    const result = yield* super.eval(node, frame)
    if (result instanceof RecordValue && (ts.isObjectLiteralExpression(node) || ts.isArrayLiteralExpression(node) || ts.isNewExpression(node))) {
      this.identify(result, this.allocate("allocation", node))
    }
    return result
  }
}
