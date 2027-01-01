import type { BindingName, Expression, FunctionLikeDeclaration, Identifier, Node, SourceFile, Statement } from "typescript"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { Boundary, type Site } from "./model"
import { execute, statements } from "./execute"
import { evaluate } from "./expressions"
import { ordinaryMember } from "./primitives"
import { BrowserPromise, Closure, JavaScriptThrow, Native, ProjectedInput, RecordValue, Scope, URLPart, asPrimitive, type Evaluation, type Value } from "./values"
import type { Scheduler } from "./schedule"

export interface Host {
  global(name: string, node: Node): Value
  read(receiver: Value, key: string, node: Node): { readonly value: Value } | undefined
  write(receiver: Value, key: string, value: Value, node: Node): boolean
  compare(left: Value, right: Value, node: Node): boolean | undefined
  instanceOf(left: Value, right: Value, node: Node): boolean
  namespace(node: Identifier): Value | undefined
}

export interface Frame {
  readonly scope: Scope
  readonly receiver: Value
}

export const propertyKey = (value: Value, node: Node): string => String(asPrimitive(value, node))

export const isCallable = (value: Value): value is Native | Closure => value instanceof Native || value instanceof Closure

export class VM {
  readonly ts: DataflowProgram["ts"]
  readonly modules = new Map<SourceFile, Frame>()
  readonly shortChain = new WeakSet<Node>()
  private fuel: number
  private depth = 0

  constructor(
    readonly program: DataflowProgram,
    readonly schedule: Scheduler,
    readonly host: Host,
    readonly site: (node: Node) => Site,
    stepLimit: number
  ) {
    this.ts = program.ts
    this.fuel = stepLimit
  }

  key(node: Identifier): string {
    return this.program.symbolId(node) ?? node.text
  }

  step(node: Node): void {
    if (this.schedule.signal?.aborted) throw new Boundary("Browser source verification was cancelled.", node)
    if (--this.fuel < 0) throw new Boundary("The lowered program exceeded its instruction bound.", node)
  }

  frame(source: SourceFile): Frame {
    const frame = this.modules.get(source) ?? { scope: new Scope(undefined, true), receiver: undefined }
    this.modules.set(source, frame)
    return frame
  }

  lookup(node: Identifier, frame: Frame): Value {
    const key = this.key(node)
    if (frame.scope.has(key)) return frame.scope.get(key)
    const sym = this.program.symbolOf(node)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    const owner = decl === undefined ? undefined : this.modules.get(decl.getSourceFile())
    if (owner?.scope.has(key)) return owner.scope.get(key)
    if (decl === undefined || decl.getSourceFile().fileName === "/__sp_dataflow_lib/lib.sp-dataflow.d.ts") return this.host.global(node.text, node)
    const namespace = this.host.namespace(node)
    if (namespace !== undefined) return namespace
    throw new Boundary(`The value of '${node.text}' is unavailable in the local module projection.`, node)
  }

  assign(node: Identifier, frame: Frame, value: Value): void {
    const key = this.key(node)
    if (!frame.scope.has(key)) throw new Boundary("Assignment to an imported or implicit global binding is outside the local projection.", node)
    frame.scope.set(key, value)
  }

  read(target: Value, key: string, node: Node): Value {
    if (target === null || target === undefined) throw new JavaScriptThrow(undefined, "TypeError")
    const host = this.host.read(target, key, node)
    if (host !== undefined) return host.value
    const ordinary = ordinaryMember(this, target, key, node)
    if (ordinary !== undefined) return ordinary.value
    if (target instanceof RecordValue && target.type === "Object") return target.fields.get(key)
    if (Array.isArray(target)) return undefined
    if (typeof target === "string") return undefined
    throw new Boundary(`Property '${key}' has no modeled receiver contract.`, node)
  }

  write(target: Value, key: string, value: Value, node: Node): void {
    if (target === null || target === undefined) throw new JavaScriptThrow(undefined, "TypeError")
    if (this.host.write(target, key, value, node)) return
    if (target instanceof RecordValue && target.type === "Object" && key !== "__proto__") {
      target.fields.set(key, value)
      return
    }
    if (Array.isArray(target)) {
      const index = Number(key)
      if (Number.isSafeInteger(index) && index >= 0 && index < 8192 && String(index) === key) {
        target[index] = value
        return
      }
    }
    throw new Boundary(`Property write '${key}' is outside the modeled heap.`, node)
  }

  truth(value: Value, node: Node): boolean {
    if (value instanceof ProjectedInput) return !this.equal(value, "", node)
    if (value instanceof URLPart) return true
    return Boolean(value)
  }

  equal(left: Value, right: Value, node: Node): boolean {
    return this.host.compare(left, right, node) ?? left === right
  }

  *bindings(name: BindingName, fn: (id: Identifier) => void): Evaluation<void> {
    if (this.ts.isIdentifier(name)) {
      fn(name)
      return
    }
    for (const element of name.elements) {
      if (!this.ts.isOmittedExpression(element)) yield* this.bindings(element.name, fn)
    }
  }

  predeclare(name: BindingName, scope: Scope, mode: "const" | "let" | "var"): void {
    this.schedule.synchronous(
      this.bindings(name, (id) => {
        if (mode === "var") scope.allocateVar(this.key(id))
        else scope.declare(this.key(id), mode === "const")
      }),
      name
    )
  }

  *bind(name: BindingName, value: Value, frame: Frame, target = frame.scope): Evaluation<void> {
    const { ts } = this
    if (ts.isIdentifier(name)) {
      target.initialize(this.key(name), value)
      return
    }
    const array = ts.isArrayBindingPattern(name)
    if (array && !Array.isArray(value) && typeof value !== "string") throw new Boundary("Destructuring requires a modeled iterator.", name)
    for (const [index, item] of name.elements.entries()) {
      if (ts.isOmittedExpression(item)) continue
      if (item.dotDotDotToken) {
        if (!array || (!Array.isArray(value) && typeof value !== "string")) throw new Boundary("Object rest binding is not lowered.", item)
        yield* this.bind(item.name, Array.from(value as readonly Value[]).slice(index), frame, target)
        continue
      }
      const source = item.propertyName ?? item.name
      const key = array
        ? String(index)
        : ts.isComputedPropertyName(source)
          ? propertyKey(yield* this.eval(source.expression, frame), source)
          : ts.isIdentifier(source) || ts.isStringLiteralLike(source) || ts.isNumericLiteral(source)
            ? source.text
            : undefined
      if (key === undefined) throw new Boundary("The property key for the binding could not be resolved.", item)
      const member = array && typeof value === "string" ? Array.from(value)[index] : this.read(value, key, item)
      yield* this.bind(item.name, member === undefined && item.initializer ? yield* this.eval(item.initializer, frame) : member, frame, target)
    }
  }

  hoistVars(nodes: readonly Node[], scope: Scope): void {
    const visit = (node: Node): void => {
      if (this.ts.isFunctionLike(node)) return
      if (this.ts.isVariableDeclarationList(node) && (node.flags & this.ts.NodeFlags.BlockScoped) === 0) {
        for (const decl of node.declarations) this.predeclare(decl.name, scope, "var")
      }
      this.ts.forEachChild(node, visit)
    }
    for (const node of nodes) visit(node)
  }

  installFunctions(lines: readonly Statement[], frame: Frame): void {
    for (const line of lines) {
      if (this.ts.isFunctionDeclaration(line) && line.name && line.body) frame.scope.initialize(this.key(line.name), new Closure(line, frame.scope, frame.receiver))
    }
  }

  eval(node: Expression, frame: Frame): Evaluation {
    return evaluate(this, node, frame)
  }

  runStatement(node: Statement, frame: Frame) {
    return execute(this, node, frame)
  }

  invoke(callable: Value, args: readonly Value[], node: Node, receiver?: Value): Value {
    if (callable instanceof Native) return callable.call(args, node, receiver)
    if (!(callable instanceof Closure)) throw new JavaScriptThrow(undefined, "TypeError")
    if (++this.depth > 32) throw new Boundary("The local call-depth bound was reached.", node)
    try {
      const declaration = callable.node
      if (declaration.asteriskToken || !declaration.body) throw new Boundary("Generator or external callable execution is unavailable.", declaration)
      const evaluation = this.body(callable, args, receiver)
      const asynchronous = declaration.modifiers?.some((item) => item.kind === this.ts.SyntaxKind.AsyncKeyword) ?? false
      return asynchronous ? this.schedule.start(evaluation) : this.schedule.synchronous(evaluation, node)
    } finally {
      this.depth -= 1
    }
  }

  private *body(callable: Closure, args: readonly Value[], receiver: Value): Evaluation {
    const { ts } = this
    const declaration = callable.node
    const body = declaration.body!
    const frame: Frame = {
      scope: new Scope(callable.scope, true),
      receiver: ts.isArrowFunction(declaration) ? callable.lexicalThis : receiver,
    }
    for (const param of declaration.parameters) this.predeclare(param.name, frame.scope, "let")
    for (const [index, param] of declaration.parameters.entries()) {
      const value = param.dotDotDotToken ? args.slice(index) : args[index]
      yield* this.bind(param.name, value === undefined && param.initializer ? yield* this.eval(param.initializer, frame) : value, frame)
    }
    if (!ts.isBlock(body)) return yield* this.eval(body, frame)
    this.hoistVars(body.statements, frame.scope)
    const flow = yield* statements(this, body.statements, frame)
    return flow.kind === "return" ? flow.value : undefined
  }

  module(source: SourceFile): BrowserPromise {
    const frame = this.frame(source)
    this.hoistVars(source.statements, frame.scope)
    return this.schedule.start(
      (function* (vm: VM): Evaluation {
        yield* statements(vm, source.statements, frame)
        return undefined
      })(this)
    )
  }

  callable(node: FunctionLikeDeclaration): Closure {
    const frame = this.frame(node.getSourceFile())
    return new Closure(node, frame.scope, frame.receiver)
  }
}

export const bindingMode = (vm: VM, flags: number): "const" | "let" | "var" =>
  (flags & vm.ts.NodeFlags.Const) !== 0 ? "const" : (flags & vm.ts.NodeFlags.Let) !== 0 ? "let" : "var"

export const requirePromise = (value: Value, node: Node): BrowserPromise => {
  if (!(value instanceof BrowserPromise)) throw new Boundary("The value is not a modeled promise.", node)
  return value
}
