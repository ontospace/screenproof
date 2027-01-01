import type { FunctionLikeDeclaration, Identifier, Node, SourceFile } from "../../../lang/ts"
import { bind, block, prepare, prepareVars, statement } from "./control"
import { evaluate, reference } from "./expressions"
import { Opaque } from "./model"
import type { Scheduler } from "./scheduler"
import { ambient, fileOf, hostGlobals, imports, origin, type Project } from "./source"
import { standardCall, standardGet, standardSet, standardGlobals } from "./standard"
import {
  Builtin,
  Closure,
  Future,
  ListValue,
  RecordValue,
  Return,
  Scope,
  ScriptThrow,
  Unknown,
  isScalar,
  known,
  readsOf,
  scalar,
  string,
  undef,
  withReads,
  type Completion,
  type Realm,
  type Run,
  type Value,
} from "./values"

export interface Frame {
  readonly scope: Scope
  readonly vars: Scope
  readonly realm: Realm
  readonly thisValue: Value
  readonly reads: readonly number[]
}

export const unhandled = Symbol("unhandled host operation")
export type Unhandled = typeof unhandled

export interface HostHooks {
  global(name: string, frame: Frame, node: Node): Value | Unhandled
  get(receiver: Value, key: string, node: Node, frame: Frame): Run<Value | Unhandled>
  set(receiver: Value, key: string, value: Value, node: Node, frame: Frame): Run<boolean>
  call(target: Builtin, args: readonly Value[], receiver: Value, node: Node, frame: Frame, constructing: boolean): Run<Value | Unhandled>
}

export class Vm {
  readonly ts: Project["df"]["ts"]
  private callDepth = 0

  constructor(
    readonly project: Project,
    readonly schedule: Scheduler,
    readonly host: HostHooks
  ) {
    this.ts = project.df.ts
  }

  frame(realm: Realm, scope: Scope, thisValue: Value = undef, reads: readonly number[] = []): Frame {
    return { scope, vars: scope, realm, thisValue, reads }
  }

  scope(frame: Frame): Frame {
    return { ...frame, scope: new Scope(frame.scope) }
  }

  branch(frame: Frame, value: Value): Frame {
    const sources = readsOf(value)
    return sources.length === 0 ? frame : { ...frame, reads: [...new Set([...frame.reads, ...sources])] }
  }

  callable(value: Value): value is Builtin | Closure {
    return value instanceof Builtin || value instanceof Closure
  }

  async closure(node: FunctionLikeDeclaration, frame: Frame): Promise<Closure> {
    const { ts } = this
    const asynchronous = ts.canHaveModifiers(node) && ts.getModifiers(node)?.some((modifier) => modifier.kind === ts.SyntaxKind.AsyncKeyword) === true
    const environment = ts.isFunctionExpression(node) && node.name !== undefined ? new Scope(frame.scope) : frame.scope
    const closure = new Closure(node, environment, frame.realm, frame.thisValue, asynchronous)
    if (ts.isFunctionExpression(node) && node.name !== undefined) environment.declare(await this.key(node.name), true, closure)
    return closure
  }

  async key(node: Identifier): Promise<string> {
    return (await this.project.df.symbolId(node)) ?? node.text
  }

  async lookup(node: Identifier, frame: Frame, shorthand = false): Promise<Value> {
    const { df } = this.project
    const shorthandValue =
      shorthand && this.ts.isShorthandPropertyAssignment(node.parent) ? (await df.checker.getShorthandAssignmentValueSymbol(node.parent))?.valueDeclaration : undefined
    const alternate = shorthandValue && "name" in shorthandValue && this.ts.isIdentifier(shorthandValue.name as Node) ? (shorthandValue.name as Identifier) : node
    const key = await this.key(alternate)
    const bound = frame.scope.get(key)
    if (bound !== undefined) {
      if (bound.value === undefined) throw new ScriptThrow(undefined, "ReferenceError", "Binding is not initialized")
      return bound.value
    }
    const symbol = await df.symbolOf(alternate)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    const source = declaration?.getSourceFile()
    if (source !== undefined && !source.isDeclarationFile) {
      const other = frame.realm.modules.get(fileOf(source))?.scope.get(key)
      if (other?.value !== undefined) return other.value
      const packageValue = await this.externalImport(alternate, frame)
      if (packageValue !== undefined) return packageValue
      if (declaration !== undefined && source === node.getSourceFile()) return new Unknown(`The value of '${node.text}' is unresolved in its source scope.`)
      return new Unknown(`Imported binding '${node.text}' is not initialized in this realm.`)
    }
    if (node.text === "undefined") return undef
    if (node.text === "NaN") return scalar(NaN)
    if (node.text === "Infinity") return scalar(Infinity)
    if (hostGlobals.has(node.text) && (await ambient(df, alternate))) {
      const value = this.host.global(node.text, frame, node)
      if (value !== unhandled) return value
    }
    if (standardGlobals.has(node.text) && (await ambient(df, alternate))) return new Builtin(node.text)
    return new Unknown(`Global binding '${node.text}' is unavailable.`)
  }

  private async externalImport(node: Identifier, frame: Frame): Promise<Value | undefined> {
    const { ts } = this
    const declaration = (await this.project.df.checker.getSymbolAtLocation(node))?.declarations?.[0]
    if (declaration === undefined) return undefined
    let parent: Node = declaration
    while (!ts.isImportDeclaration(parent) && !ts.isSourceFile(parent)) parent = parent.parent
    if (!ts.isImportDeclaration(parent) || !ts.isStringLiteralLike(parent.moduleSpecifier)) return undefined
    if (parent.moduleSpecifier.text === "idb") {
      if (ts.isImportSpecifier(declaration)) return new Builtin("idb." + (declaration.propertyName ?? declaration.name).text)
      if (ts.isNamespaceImport(declaration)) return new Builtin("idb")
    }
    if (ts.isNamespaceImport(declaration)) {
      const local = this.project.dependency(fileOf(node.getSourceFile()), parent.moduleSpecifier.text)
      const source = local === undefined ? undefined : frame.realm.modules.get(local)
      const symbol = source === undefined ? undefined : await this.project.df.checker.getSymbolAtLocation(source.source)
      if (source !== undefined && symbol !== undefined) {
        const namespace = new RecordValue("namespace")
        for (const exp of await this.project.df.checker.getExportsOfModule(symbol)) {
          const member = (exp.flags & ts.SymbolFlags.Alias) === 0 ? exp : await this.project.df.checker.getAliasedSymbol(exp)
          const def = member.valueDeclaration ?? member.declarations?.[0]
          const id = def !== undefined && "name" in def && ts.isIdentifier(def.name as Node) ? await this.key(def.name as Identifier) : undefined
          const value = id === undefined || def === undefined ? undefined : frame.realm.modules.get(fileOf(def.getSourceFile()))?.scope.get(id)?.value
          if (value !== undefined) namespace.properties.set(exp.name, value)
        }
        return namespace
      }
    }
    return undefined
  }

  async assign(node: Identifier, value: Value, frame: Frame): Promise<void> {
    if (frame.scope.get(await this.key(node)) !== undefined) frame.scope.assign(await this.key(node), withReads(value, frame.reads), node)
    else {
      // But a global event-handler property is already a binding in an ES module.
      if (!(await ambient(this.project.df, node)) || !["onmessage", "onmessageerror", "onconnect", "onload", "onstorage"].includes(node.text))
        throw new Opaque(node, `An unresolved script assignment targets '${node.text}'.`)
      frame.realm.global.setProperty(node.text, value)
    }
  }

  importMeta(node: Node): Value {
    const result = new RecordValue()
    const path = fileOf(node.getSourceFile())
    result.properties.set("url", scalar(origin + "/" + (this.project.scriptUrls.get(path) ?? path)))
    return result
  }

  async *property(node: Node, frame: Frame): Run<string> {
    const { ts } = this
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node) || ts.isNumericLiteral(node)) return node.text
    if (ts.isComputedPropertyName(node)) return string(yield* this.eval(node.expression, frame), node.expression)
    throw new Opaque(node, "The property name is unresolved.")
  }

  eval(expr: import("../../../lang/ts").Expression, frame: Frame): Run {
    return evaluate(this, expr, frame)
  }

  reference(expr: import("../../../lang/ts").Expression, frame: Frame): Awaited<ReturnType<typeof reference>> {
    return reference(this, expr, frame)
  }

  async *get(receiver: Value, key: string, node: Node, frame: Frame): Run {
    const target = known(receiver, node)
    if (target instanceof RecordValue && target.properties.has(key)) return withReads(target.properties.get(key)!, readsOf(target))
    const custom = yield* this.host.get(target, key, node, frame)
    if (custom !== unhandled) return custom
    return standardGet(this, target, key, node)
  }

  async *set(receiver: Value, key: string, value: Value, node: Node, frame: Frame): Run<void> {
    const target = known(receiver, node)
    const projected = withReads(value, frame.reads)
    if (yield* this.host.set(target, key, projected, node, frame)) return
    standardSet(target, key, projected, node)
  }

  async *construct(target: Value, args: readonly Value[], node: Node, frame: Frame): Run {
    if (!(target instanceof Builtin)) throw new Opaque(node, "Construction needs a resolved host or standard constructor.")
    const custom = yield* this.host.call(target, args, undef, node, frame, true)
    if (custom !== unhandled) return custom
    return yield* standardCall(this, target, args, undef, node, frame, true)
  }

  async *invoke(target: Value, args: readonly Value[], receiver: Value, node: Node, frame: Frame): Run {
    this.schedule.tick()
    const callable = known(target, node)
    if (callable instanceof Builtin) {
      const custom = yield* this.host.call(callable, args, receiver, node, frame, false)
      if (custom !== unhandled) return custom
      return yield* standardCall(this, callable, args, receiver, node, frame, false)
    }
    if (!(callable instanceof Closure)) throw new ScriptThrow(undefined, "TypeError", "The call target is not a function")
    const body = this.functionBody(callable, args, receiver, frame, node)
    if (!callable.asynchronous) return yield* body
    const result = new Future()
    yield* this.advance(body, result, callable.realm)
    return result
  }

  private async *functionBody(fn: Closure, args: readonly Value[], receiver: Value, caller: Frame, node: Node): Run {
    const { ts } = this
    if (fn.node.body === undefined || fn.node.asteriskToken !== undefined) throw new Opaque(node, "An external or generator callback has no ordinary function body.")
    if (++this.callDepth > 32) throw new Opaque(node, "Browser execution reached the 32-frame call bound.")
    const thisValue = ts.isArrowFunction(fn.node) ? fn.lexicalThis : receiver
    const target = this.frame(fn.realm, new Scope(fn.scope), thisValue, caller.reads)
    try {
      for (const [index, param] of fn.node.parameters.entries()) {
        const value = args[index] ?? undef
        if (param.dotDotDotToken !== undefined) {
          yield* bind(this, param.name, new ListValue(args.slice(index)), target)
          continue
        }
        yield* bind(this, param.name, isScalar(value) && value.raw === undefined && param.initializer !== undefined ? yield* this.eval(param.initializer, target) : value, target)
      }
      const body = fn.node.body
      if (!ts.isBlock(body)) return yield* this.eval(body, target)
      await prepareVars(this, body, target)
      yield* block(this, body, target)
      return undef
    } catch (error) {
      if (error instanceof Return) return error.value
      throw error
    } finally {
      this.callDepth -= 1
    }
  }

  async *await(value: Value, node: Node): Run {
    const operand = known(value, node)
    if (operand instanceof Future) return yield { kind: "wait", future: operand }
    if (operand instanceof RecordValue && operand.properties.has("then")) throw new Opaque(node, "A custom thenable needs promise adoption semantics.")
    const promise = new Future()
    this.schedule.resolve(promise, operand)
    return yield { kind: "wait", future: promise }
  }

  private async *advance(body: Run, result: Future, realm: Realm, completion: Completion = { ok: true, value: undef }): Run<void> {
    let progress = completion
    try {
      while (true) {
        const step = progress.ok ? await body.next(progress.value) : await body.throw(progress.error)
        if (step.done) {
          if (step.value instanceof RecordValue && step.value.properties.has("then"))
            throw new Opaque(realm.modules.values().next().value!.source, "A custom thenable needs promise adoption semantics.")
          this.schedule.resolve(result, step.value)
          return
        }
        if (step.value.kind === "wait") {
          const pending = step.value.future
          result.dependencies = [pending]
          this.schedule.observe(pending, (value) => {
            this.schedule.microtask(realm, "Resume awaited callback", () => this.advance(body, result, realm, value))
          })
          return
        }
        try {
          progress = { ok: true, value: yield step.value }
        } catch (error) {
          if (!(error instanceof ScriptThrow)) throw error
          progress = { ok: false, error }
        }
      }
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      this.schedule.settle(result, { ok: false, error })
    }
  }

  async *module(path: string, realm: Realm, isModule: boolean): Run<void> {
    const input = this.project.df.getSourceFile(path)
    if (input === undefined) throw new Error("A projected script must be in the project snapshot.")
    const existing = realm.modules.get(path)
    if (existing?.status === "done") return
    if (existing?.status === "initializing") throw new Opaque(input, "A circular runtime module import needs live initialization ordering.")
    const instance = { source: input, scope: new Scope(), status: "initializing" as const }
    realm.modules.set(path, instance)
    const frame = this.frame(realm, instance.scope, isModule ? undef : realm.global)
    await prepareVars(this, input, frame)
    await prepare(this, input.statements, frame)
    for (const spec of imports(this.project.df, input)) {
      if (!isModule) throw new Opaque(input, "Classic script loading cannot resolve ESM imports.")
      if (spec === "idb") continue
      const dependency = this.project.dependency(path, spec)
      if (dependency === undefined) throw new Opaque(input, `Runtime import '${spec}' is unavailable.`)
      yield* this.module(dependency, realm, true)
    }
    for (const stmt of input.statements) yield* statement(this, stmt, frame)
    realm.modules.get(path)!.status = "done"
  }

  async exported(source: SourceFile, realm: Realm): Promise<readonly { readonly name: string; readonly value: Closure }[]> {
    const module = await this.project.df.checker.getSymbolAtLocation(source)
    if (module === undefined) return []
    const functions: { name: string; value: Closure }[] = []
    for (const exp of await this.project.df.checker.getExportsOfModule(module)) {
      const symbol = (exp.flags & this.ts.SymbolFlags.Alias) === 0 ? exp : await this.project.df.checker.getAliasedSymbol(exp)
      const target = symbol.valueDeclaration
      if (target === undefined || !("name" in target) || target.name === undefined || !this.ts.isIdentifier(target.name as Node)) continue
      const key = await this.key(target.name as Identifier)
      const value = realm.modules.get(fileOf(target.getSourceFile()))?.scope.get(key)?.value
      if (value instanceof Closure) functions.push({ name: exp.name, value })
    }
    return functions
  }
}
