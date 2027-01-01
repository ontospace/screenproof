import { performance } from "node:perf_hooks"
import type { BindingName, Expression, FunctionLikeDeclaration, Identifier, Node, SourceFile, Statement } from "../../../lang/ts"
import { isStylePath } from "../../../extract/css/paths"
import type { CssSite } from "../../../extract/css/syntax"
import type { MediaEnvironment } from "../../../extract/css/media"
import { unwrapExpr } from "../../../verify/ast-utils"
import { DomTree } from "./tree"
import { DomEvents } from "./events"
import { HostDom } from "./host"
import { LiveScan } from "./live"
import { Schedule } from "./schedule"
import { DomNode, Unsupported, type DomSite } from "./model"
import { executeBlock, executeStatement } from "./control"
import { binary, unary } from "./operators"
import { evaluateJsx } from "./jsx"
import { standardCall, standardGet, standardNew, standardWrite } from "./builtins"
import { localModule, moduleImports, type DomPlan, type ProjectModel } from "./source"
import type { DomStyles } from "./styles"
import {
  Closure,
  Collection,
  JsError,
  Native,
  PendingPromise,
  RecordValue,
  Scope,
  UnknownValue,
  expectPrimitive,
  isPrimitive,
  truth,
  type Context,
  type Reference,
  type Value,
} from "./values"

export interface AwaitRequest {
  readonly promise: PendingPromise
  readonly site: CssSite
}
export type Eval<T = Value> = AsyncGenerator<AwaitRequest, T, Value>

const ambientNames = new Set([
  "document",
  "window",
  "self",
  "globalThis",
  "console",
  "Array",
  "Object",
  "Number",
  "Boolean",
  "String",
  "Math",
  "Promise",
  "Event",
  "MouseEvent",
  "PointerEvent",
  "CustomEvent",
  "TransitionEvent",
  "AnimationEvent",
  "Node",
  "Element",
  "HTMLElement",
  "ShadowRoot",
  "HTMLCollection",
  "NodeList",
  "HTMLDialogElement",
  "setTimeout",
  "clearTimeout",
  "requestAnimationFrame",
  "cancelAnimationFrame",
  "queueMicrotask",
  "matchMedia",
  "getComputedStyle",
  "parseFloat",
  "parseInt",
  "Error",
  "TypeError",
])
export const ambient = (name: string): boolean => ambientNames.has(name)

export interface VmOptions {
  readonly cap: number
  readonly motion: boolean
  readonly referenceRetarget: boolean
  readonly choices: readonly number[]
  readonly signal?: AbortSignal
  readonly deadline?: number
}

export class DomVm implements Context {
  readonly tree: DomTree
  readonly events: DomEvents
  readonly live: LiveScan
  readonly schedule: Schedule
  readonly host: HostDom
  readonly root = new Scope()
  readonly globals = new Map<string, Native>()
  readonly started = new Set<string>()
  readonly running = new Set<string>()
  readonly entryPromises: PendingPromise[] = []
  readonly shortCircuit = new WeakSet<Expression>()
  readonly receivers = new WeakMap<Expression, Value>()
  readonly ts: ProjectModel["program"]["ts"]
  private fuel: number
  private depth = 0
  constructor(
    readonly model: ProjectModel,
    readonly plan: DomPlan,
    readonly styles: DomStyles,
    environment: MediaEnvironment,
    readonly options: VmOptions
  ) {
    this.ts = model.program.ts
    this.tree = new DomTree(plan, environment)
    this.events = new DomEvents(this.tree, this, options.referenceRetarget)
    this.live = new LiveScan(this.tree, this)
    this.schedule = new Schedule(this, this.tree, styles, this.events, options.cap, options.motion, options.choices, options.signal, options.deadline)
    this.host = new HostDom(this.tree, styles, this.schedule, this.events, this.live, this)
    this.fuel = Math.min(100_000, options.cap * 100)
  }

  site(node: Node): DomSite {
    return this.model.site(node)
  }

  step(node: Node): void {
    if (--this.fuel < 0 || this.options.signal?.aborted) throw new Unsupported(this.site(node), "DOM source execution exceeded its operation bound or was cancelled.")
    if (this.options.deadline !== undefined && performance.now() > this.options.deadline) throw new Unsupported(this.site(node), "DOM source execution timed out.")
  }

  async key(node: Identifier): Promise<string> {
    return (await this.model.program.symbolId(node)) ?? "unresolved:" + node.text
  }

  private async variable(node: Identifier, scope: Scope): Promise<Value> {
    const key = await this.key(node)
    const owner = scope.owner(key)
    if (owner !== undefined) return owner.slots.get(key)
    const declaration = (await this.model.program.symbolOf(node))?.valueDeclaration ?? (await this.model.program.symbolOf(node))?.declarations?.[0]
    if (declaration === undefined || declaration.getSourceFile().fileName.includes("/__sp_dataflow_lib/")) {
      if (node.text === "undefined") return undefined
      if (node.text === "NaN") return NaN
      if (node.text === "Infinity") return Infinity
      if (ambient(node.text)) return this.global(node.text)
    }
    return new UnknownValue(`Binding '${node.text}' has no modeled initialization at line ${this.site(node).line}.`)
  }

  global(name: string): Value {
    if (name === "document") return this.tree.document
    if (name === "self" || name === "globalThis") return this.global("window")
    const old = this.globals.get(name)
    if (old !== undefined) return old
    const value = new Native(name)
    this.globals.set(name, value)
    return value
  }

  async installFunctions(statements: readonly Statement[], scope: Scope): Promise<void> {
    for (const node of statements) {
      if (this.ts.isFunctionDeclaration(node) && node.name !== undefined && node.body !== undefined) {
        scope.slots.set(await this.key(node.name), new Closure(node, scope))
      }
    }
  }

  async *bind(name: BindingName, value: Value, scope: Scope): Eval<void> {
    const { ts } = this
    if (ts.isIdentifier(name)) {
      scope.slots.set(await this.key(name), value)
      return
    }
    for (const [index, binding] of name.elements.entries()) {
      if (ts.isOmittedExpression(binding)) continue
      let member: Value
      if (binding.dotDotDotToken) {
        if (!ts.isArrayBindingPattern(name)) throw new Unsupported(this.site(binding), "Object rest destructuring requires rest-key enumeration.")
        member = this.iterable(value, this.site(binding)).slice(index)
      } else {
        const key = ts.isArrayBindingPattern(name) ? String(index) : yield* this.propertyName(binding.propertyName ?? binding.name!, scope)
        member = this.read(value, key, binding)
      }
      yield* this.bind(binding.name!, member === undefined && binding.initializer !== undefined ? yield* this.evaluate(binding.initializer, scope) : member, scope)
    }
  }

  async *propertyName(node: Node, scope: Scope): Eval<string> {
    const { ts } = this
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node) || ts.isNumericLiteral(node)) return node.text
    if (ts.isComputedPropertyName(node)) return String(expectPrimitive(yield* this.evaluate(node.expression, scope), this.site(node)))
    throw new Unsupported(this.site(node), "Property key is outside this DOM projection.")
  }

  read(receiver: Value, key: string, node: Node): Value {
    if (receiver instanceof UnknownValue) return receiver
    if (receiver == null) throw new JsError("TypeError: property access on null or undefined.")
    const dom = this.host.get(receiver, key, node)
    if (dom !== undefined) return dom.value
    const value = standardGet(this, receiver, key, node)
    if (value !== undefined) return value.value
    return new UnknownValue(`Cannot resolve member '${key}' on the modeled receiver at line ${this.site(node).line}.`)
  }

  write(receiver: Value, key: string, value: Value, site: CssSite): void {
    if (receiver == null) throw new JsError("TypeError: property assignment on null or undefined.")
    if (this.host.write(receiver, key, value, site) || standardWrite(this, receiver, key, value)) return
    throw new Unsupported(site, `Write to member '${key}' is outside this DOM projection.`)
  }

  async *reference(target: Expression, scope: Scope): Eval<Reference> {
    const { ts } = this
    const expression = unwrapExpr(ts, target)
    if (ts.isIdentifier(expression)) {
      const key = await this.key(expression)
      const owner = scope.owner(key)
      if (owner === undefined) throw new Unsupported(this.site(target), `Write to unresolved binding '${expression.text}'.`)
      const declaration = (await this.model.program.symbolOf(expression))?.valueDeclaration
      if (
        declaration !== undefined &&
        ts.isVariableDeclaration(declaration) &&
        ts.isVariableDeclarationList(declaration.parent) &&
        (declaration.parent.flags & ts.NodeFlags.Const) !== 0
      )
        throw new JsError("TypeError: assignment to const binding.")
      return { get: () => owner.slots.get(key), set: (value) => owner.slots.set(key, value) }
    }
    if (ts.isPropertyAccessExpression(expression) || ts.isElementAccessExpression(expression)) {
      const receiver = yield* this.evaluate(expression.expression, scope)
      const key = ts.isPropertyAccessExpression(expression)
        ? expression.name.text
        : String(expectPrimitive(yield* this.evaluate(expression.argumentExpression, scope), this.site(expression)))
      return { get: () => this.read(receiver, key, expression), set: (value) => this.write(receiver, key, value, this.site(expression)) }
    }
    throw new Unsupported(this.site(target), "Assignment target requires additional destructuring or reference semantics.")
  }

  iterable(value: Value, site: CssSite): Value[] {
    if (Array.isArray(value)) return [...value]
    if (value instanceof Collection) return [...value.values()]
    if (typeof value === "string") return [...value]
    throw new Unsupported(site, value instanceof UnknownValue ? value.reason : "Cannot resolve DOM iterable.")
  }

  async *list(items: readonly Expression[], scope: Scope): Eval<Value[]> {
    const result: Value[] = []
    for (const item of items) {
      if (this.ts.isSpreadElement(item)) result.push(...this.iterable(yield* this.evaluate(item.expression, scope), this.site(item)))
      else result.push(this.ts.isOmittedExpression(item) ? undefined : yield* this.evaluate(item, scope))
    }
    return result
  }

  async *evaluate(original: Expression, scope: Scope): Eval {
    const { ts } = this
    this.step(original)
    this.shortCircuit.delete(original)
    this.receivers.delete(original)
    this.live.lengths.delete(original)
    this.live.origins.delete(original)
    const expression = unwrapExpr(ts, original)
    const site = this.site(expression)
    const K = ts.SyntaxKind
    if (expression.kind === K.TrueKeyword || expression.kind === K.FalseKeyword) return expression.kind === K.TrueKeyword
    if (expression.kind === K.NullKeyword) return null
    if (expression.kind === K.ThisKeyword) return scope.thisValue()
    if (ts.isStringLiteralLike(expression)) return expression.text
    if (ts.isNumericLiteral(expression)) return Number(expression.text)
    if (ts.isBigIntLiteral(expression)) return BigInt(expression.text.slice(0, -1))
    if (ts.isIdentifier(expression)) return await this.variable(expression, scope)
    if (ts.isFunctionExpression(expression) || ts.isArrowFunction(expression)) return new Closure(expression, scope)
    if (ts.isArrayLiteralExpression(expression)) {
      const list = yield* this.list(expression.elements, scope)
      if (expression.elements.length === 1 && ts.isSpreadElement(expression.elements[0]!)) {
        // The snapshot array is always a plain JS array. If spread used an
        // HTMLCollection, preserve its provenance for index comparison.
        const origin = this.live.origins.get(expression.elements[0].expression)
        if (origin !== undefined)
          this.live.arrays.set(list, new Collection(origin.owner, () => list.filter((item): item is DomNode => item instanceof DomNode), false, "array snapshot"))
      }
      return list
    }
    if (ts.isObjectLiteralExpression(expression)) {
      const object = new RecordValue()
      for (const field of expression.properties) {
        if (ts.isSpreadAssignment(field)) {
          const input = yield* this.evaluate(field.expression, scope)
          if (input == null) continue
          if (!(input instanceof RecordValue)) throw new Unsupported(site, "An object spread needs property enumeration.")
          for (const [key, value] of input.fields) object.fields.set(key, value)
        } else {
          const name = yield* this.propertyName(field.name, scope)
          if (name === "__proto__") throw new Unsupported(site, "An explicit object prototype is outside this DOM projection.")
          if (ts.isPropertyAssignment(field)) object.fields.set(name, yield* this.evaluate(field.initializer, scope))
          else if (ts.isShorthandPropertyAssignment(field)) {
            const declaration = (await this.model.program.checker.getShorthandAssignmentValueSymbol(field))?.valueDeclaration
            const target = declaration !== undefined && "name" in declaration && ts.isIdentifier(declaration.name as Node) ? (declaration.name as Identifier) : field.name
            object.fields.set(name, await this.variable(target, scope))
          } else if (ts.isMethodDeclaration(field)) object.fields.set(name, new Closure(field, scope))
          else throw new Unsupported(site, "Object getter or setter behavior is outside this DOM projection.")
        }
      }
      return object
    }
    if (ts.isPropertyAccessExpression(expression) || ts.isElementAccessExpression(expression)) {
      const receiver = yield* this.evaluate(expression.expression, scope)
      if ((expression.questionDotToken !== undefined && receiver == null) || (ts.isOptionalChain(expression) && this.shortCircuit.has(expression.expression))) {
        this.shortCircuit.add(original)
        return undefined
      }
      const key = ts.isPropertyAccessExpression(expression) ? expression.name.text : String(expectPrimitive(yield* this.evaluate(expression.argumentExpression, scope), site))
      this.receivers.set(original, receiver)
      const result = this.read(receiver, key, original)
      if (result instanceof Collection) this.live.origins.set(original, result)
      return result
    }
    if (ts.isCallExpression(expression) || ts.isNewExpression(expression)) {
      const callee = yield* this.evaluate(expression.expression, scope)
      if (
        ts.isCallExpression(expression) &&
        ((expression.questionDotToken !== undefined && callee == null) || (ts.isOptionalChain(expression) && this.shortCircuit.has(expression.expression)))
      ) {
        this.shortCircuit.add(original)
        return undefined
      }
      const args = yield* this.list(expression.arguments ?? [], scope)
      const result = ts.isNewExpression(expression) ? await standardNew(this, callee, args, site) : await this.invoke(callee, args, site, this.receivers.get(expression.expression))
      if (result instanceof Collection) this.live.origins.set(original, result)
      return result
    }
    if (ts.isAwaitExpression(expression)) {
      const result = yield* this.evaluate(expression.expression, scope)
      const promise = await this.asPromise(result, site)
      this.schedule.observe(promise, site)
      return yield { promise, site }
    }
    if (ts.isConditionalExpression(expression)) {
      const test = truth(yield* this.evaluate(expression.condition, scope), site)
      return yield* this.evaluate(test ? expression.whenTrue : expression.whenFalse, scope)
    }
    if (ts.isBinaryExpression(expression)) {
      const value = yield* binary(this, expression, scope)
      if (original !== expression) this.live.offset(original, expression, 0)
      return value
    }
    if (ts.isPrefixUnaryExpression(expression) || ts.isPostfixUnaryExpression(expression)) return yield* unary(this, expression, scope)
    if (ts.isVoidExpression(expression)) {
      yield* this.evaluate(expression.expression, scope)
      return undefined
    }
    if (ts.isTypeOfExpression(expression)) {
      const value = yield* this.evaluate(expression.expression, scope)
      if (value instanceof UnknownValue) return value
      return value instanceof Native || value instanceof Closure ? "function" : typeof value
    }
    if (ts.isTemplateExpression(expression)) {
      let value = expression.head.text
      for (const part of expression.templateSpans) value += String(expectPrimitive(yield* this.evaluate(part.expression, scope), site)) + part.literal.text
      return value
    }
    if (ts.isJsxElement(expression) || ts.isJsxSelfClosingElement(expression) || ts.isJsxFragment(expression)) return yield* evaluateJsx(this, expression, scope)
    throw new Unsupported(site, `Expression '${K[expression.kind]}' is outside the DOM model.`)
  }

  async asPromise(value: Value, site: CssSite): Promise<PendingPromise> {
    if (value instanceof PendingPromise) return value
    if (value instanceof UnknownValue || (value instanceof RecordValue && value.fields.has("then"))) {
      throw new Unsupported(site, value instanceof UnknownValue ? value.reason : "Custom thenable execution is outside this DOM projection.")
    }
    const promise = new PendingPromise(site)
    await this.schedule.resolve(promise, value)
    return promise
  }

  async invoke(callable: Value, args: readonly Value[], site: CssSite, receiver?: Value): Promise<Value> {
    if (callable instanceof Native) {
      if (callable.invoke !== undefined) return await callable.invoke(args, site)
      const dom = await this.host.call(callable, args, site, receiver)
      return dom !== undefined ? dom.value : await standardCall(this, callable, args, site)
    }
    if (!(callable instanceof Closure)) {
      if (callable == null || isPrimitive(callable)) throw new JsError("TypeError: value is not callable.")
      throw new Unsupported(site, callable instanceof UnknownValue ? callable.reason : "Cannot resolve the called function.")
    }
    this.depth += 1
    if (this.depth > 40) throw new Unsupported(site, "DOM helper recursion exceeded the call-depth bound.")
    try {
      const run = this.callBody(callable, args, receiver)
      if (this.ts.getCombinedModifierFlags(callable.node) & this.ts.ModifierFlags.Async) {
        const result = new PendingPromise(site)
        await this.start(run, result)
        return result
      }
      return await this.sync(run, site)
    } finally {
      this.depth -= 1
    }
  }

  private async *callBody(callable: Closure, args: readonly Value[], receiver?: Value): Eval {
    const { node, scope: parent } = callable
    const scope = new Scope(parent, this.ts.isArrowFunction(node) ? parent.thisValue() : receiver)
    for (const [index, parameter] of node.parameters.entries()) {
      const raw = parameter.dotDotDotToken ? args.slice(index) : args[index]
      yield* this.bind(parameter.name, raw === undefined && parameter.initializer !== undefined ? yield* this.evaluate(parameter.initializer, scope) : raw, scope)
    }
    if (node.body === undefined) throw new Unsupported(this.site(node), "A declared function has no executable source.")
    if (!this.ts.isBlock(node.body)) return yield* this.evaluate(node.body, scope)
    const result = yield* executeBlock(this, node.body.statements, scope)
    return result.kind === "return" ? result.value : undefined
  }

  async sync<T>(run: Eval<T>, site: CssSite): Promise<T> {
    const first = await run.next()
    if (first.done !== true) throw new Unsupported(site, "An asynchronous source operation escaped its task scope.")
    return first.value
  }

  private async start(run: Eval, result: PendingPromise): Promise<void> {
    const resume = async (settled?: PendingPromise): Promise<void> => {
      try {
        const next = settled?.status === "rejected" ? await run.throw(new JsError(settled.value)) : await run.next(settled?.value)
        if (next.done === true) {
          await this.schedule.resolve(result, next.value)
          return
        }
        result.dependencies.add(next.value.promise)
        await this.schedule.notify(next.value.promise, resume)
      } catch (error) {
        await this.schedule.catchPromise(result, error)
      }
    }
    await resume()
  }

  async load(path: string, top: boolean = false): Promise<void> {
    if (this.started.has(path)) return
    const file = this.model.program.getSourceFile(path)
    if (file === undefined) throw new Unsupported({ file: path, line: 1 }, "The module source is unavailable.")
    if (this.running.has(path)) throw new Unsupported(this.site(file), "Cyclic initialization requires live module binding evaluation.")
    this.running.add(path)
    try {
      for (const reference of moduleImports(this.model.program, file)) {
        const local = localModule(this.model, file, reference)
        if (local !== undefined) await this.load(local)
        else if (!isStylePath(reference) && reference !== "react" && reference !== "react/jsx-runtime") {
          throw new Unsupported(this.site(file), `External module '${reference}' has unresolved side effects.`)
        }
      }
      await this.installFunctions(file.statements, this.root)
      const run = this.entry(file)
      if (top) {
        const promise = new PendingPromise(this.site(file))
        this.entryPromises.push(promise)
        await this.start(run, promise)
      } else await this.sync(run, this.site(file))
      this.started.add(path)
    } finally {
      this.running.delete(path)
    }
  }

  private async *entry(file: SourceFile): Eval {
    const { ts } = this
    for (const node of file.statements) {
      if (ts.isImportDeclaration(node) || ts.isExportDeclaration(node) || ts.isExportAssignment(node)) continue
      yield* executeStatement(this, node, this.root)
    }
    return undefined
  }

  async closure(node: FunctionLikeDeclaration): Promise<Closure> {
    if (node.name !== undefined && this.ts.isIdentifier(node.name)) {
      const value = await this.variable(node.name, this.root)
      if (value instanceof Closure) return value
    }
    return new Closure(node, this.root)
  }
}
