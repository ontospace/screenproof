import type { ExportAssignment, Expression, FunctionLikeDeclaration, NewExpression, Node, PropertyName } from "../../../lang/ts"
import { SYNTHETIC_LIB_PATH } from "../../../verify/ts-dataflow/lib-source"
import { functionBody, iterationValues, strictDirective } from "./control"
import { assign, expression } from "./expressions"
import { constructHost, nativeMember, globalValue } from "./host"
import { invokeHost } from "./invoke"
import { Environment, RuntimeThrow, Uninitialized, callable, isCode, isRef, isText, same, textOf, type Callable, type Code, type Ref, type Stores, type Value } from "./model"
import { startAsync } from "./scheduler"
import type { Interpreter, Runtime } from "./runtime"

export class Vm implements Interpreter {
  constructor(
    readonly runtime: Runtime,
    readonly requireModule: (specifier: string, site: Node) => Value | Promise<Value>,
    readonly defaultExport: (stmt: ExportAssignment, value: Value) => void
  ) {}

  expr(node: Expression, env: Environment): Code<Value> {
    return expression(this, node, env)
  }
  assign(node: Expression, env: Environment, value: Value): Code<Value> {
    return assign(this, node, env, value)
  }
  iterable(value: Value, node: Node): readonly Value[] {
    return iterationValues(this, value, node)
  }
  async global(name: string, node: Node): Promise<{ readonly found: boolean; readonly value: Value }> {
    const symbol = await this.runtime.program.checker.getSymbolAtLocation(node)
    const declarations = symbol?.declarations
    if (declarations !== undefined && declarations.some((d) => d.getSourceFile().fileName !== SYNTHETIC_LIB_PATH)) return { found: false, value: undefined }
    return globalValue(this, name, node)
  }
  equal(left: Value, right: Value): boolean {
    for (const value of [left, right]) if (isRef(value) && this.runtime.object(value).tag === "error") this.runtime.inspectedErrors.add(value.id)
    if (((isText(left) && left.open) || (isText(right) && right.open)) && left !== right) this.runtime.notes.add("An equality branch uses a sampled string domain.")
    if (isRef(left) && isRef(right)) return left.id === right.id
    return same(left, right)
  }
  toKey(value: Value, node: Node): string {
    if (isRef(value) || callable(value)) return this.runtime.unsupported(node, "The property key requires object coercion.")
    if (isText(value) && value.open) this.runtime.issue(node, "A computed property key uses a sampled string domain.")
    return textOf(value) ?? String(value)
  }
  async *propertyName(node: PropertyName, env: Environment): Code<string> {
    const r = this.runtime
    const ts = r.ts
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node) || ts.isNumericLiteral(node) || ts.isPrivateIdentifier(node)) return node.text
    if (ts.isComputedPropertyName(node)) return this.toKey(yield* this.expr(node.expression, env), node)
    return r.unsupported(node, "Unsupported named property.")
  }
  get(value: Value, property: string, node: Node): Value {
    const r = this.runtime
    if (isRef(value)) {
      const entry = r.object(value)
      if (entry.tag === "error") r.inspectedErrors.add(value.id)
      const binding = entry.bindings?.get(property)
      if (binding !== undefined) {
        if (binding.value === Uninitialized) throw new RuntimeThrow(r.error("The imported binding is not initialized"))
        return binding.value
      }
      if (entry.fields.has(property)) return entry.fields.get(property)
      if (entry.items !== undefined) {
        if (property === "length") return entry.items.length
        const index = Number(property)
        if (Number.isInteger(index) && index >= 0 && String(index) === property) return entry.items[index]
      }
      if (entry.byteLength !== undefined && (property === "length" || property === "byteLength")) return entry.byteLength
    }
    const text = textOf(value)
    if (text !== undefined) {
      if (property === "length") {
        if (isText(value) && value.open) r.issue(node, "The code compares a sampled string length.")
        return text.length
      }
      const index = Number(property)
      if (Number.isSafeInteger(index) && index >= 0 && String(index) === property) return text[index]
    }
    if (value === null || value === undefined) throw new RuntimeThrow(r.error("Cannot read properties of a nullish value"))
    return nativeMember(this, value, property, node)
  }
  set(ref: Value, property: string, value: Value, node: Node): void {
    const r = this.runtime
    if (!isRef(ref)) throw new RuntimeThrow(r.error("The assignment receiver is not an object"))
    const entry = r.object(ref)
    if (entry.items !== undefined) {
      const index = Number(property)
      if (property === "length") {
        if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0 || value > 1000)
          return r.unsupported(node, "The array length is outside the executable projection.")
        entry.items.length = value
        return
      }
      if (Number.isSafeInteger(index) && index >= 0 && String(index) === property) {
        if (index > 1000) return r.unsupported(node, "The array index is outside the executable projection.")
        entry.items[index] = value
        return
      }
    }
    if (entry.tag === "namespace") return r.unsupported(node, "Mutation of a native module namespace is outside this model.")
    if (property === "__proto__") return r.unsupported(node, "Prototype mutation needs a modeled prototype graph.")
    entry.fields.set(property, value)
  }
  async *construct(target: Value, args: readonly Value[], node: NewExpression): Code<Value> {
    if (!callable(target)) throw new RuntimeThrow(this.runtime.error("The target is not a constructor"))
    if (target.kind !== "native") return this.runtime.unsupported(node, "A user constructor requires a modeled prototype and instance layout.")
    return yield* constructHost(this, target, args, node)
  }
  async *invoke(fn: Callable, args: readonly Value[], receiver: Value, source: Node, intent?: Stores): Code<Value> {
    const r = this.runtime
    r.step(source)
    if (fn.kind === "native") return yield* invokeHost(this, fn, args, receiver, source)
    if (fn.kind === "queued") return yield* this.invoke(fn.target, args, receiver, source, intent ?? fn.context)
    if (fn.kind === "internal") {
      r.patchLevel++
      const result = await fn.run(args, source)
      return isCode(result) ? yield* result : result
    }
    if (fn.kind === "bound") {
      const previous = r.stores
      const expected = r.intended
      if (fn.context !== undefined) {
        r.stores = fn.context
        r.intended = fn.context
      }
      try {
        return yield* this.invoke(fn.target, [...fn.args, ...args], fn.dynamicReceiver === true ? receiver : fn.receiver, source, fn.context ?? intent)
      } finally {
        if (fn.context !== undefined) {
          r.stores = previous
          r.intended = expected
        }
      }
    }
    const decl = fn.node as FunctionLikeDeclaration
    if ("asteriskToken" in decl && decl.asteriskToken !== undefined) return r.unsupported(decl, "Generator callbacks need an explicit iterator scheduler.")
    const arrow = r.ts.isArrowFunction(decl)
    const strict = fn.env.strict || (decl.body !== undefined && r.ts.isBlock(decl.body) && strictDirective(r.ts, decl.body.statements))
    const exact = arrow ? fn.env.receiverExact : strict || isRef(receiver) || callable(receiver)
    const env = new Environment(fn.env, arrow ? fn.env.receiver : receiver, strict, exact)
    if (r.ts.isFunctionExpression(decl) && decl.name !== undefined) {
      const key = await r.sourceBinding(decl.name)
      env.values.set(key, { value: fn })
      env.readOnly.add(key)
    }
    const async = (r.ts.getCombinedModifierFlags(decl) & r.ts.ModifierFlags.Async) !== 0
    const code = functionBody(this, decl, env, args)
    const previous = r.intended
    r.intended = intent ?? new Map([...previous, ...fn.captured])
    try {
      if (async) return await startAsync(this, code)
      return yield* code
    } finally {
      r.intended = previous
    }
  }
}

export const objectOption = (vm: Vm, options: Value, key: string, node: Node): Value =>
  options !== undefined && options !== null && typeof options === "object" ? vm.get(options, key, node) : undefined

export const isKind = (vm: Vm, value: Value, tag: import("./model").HeapObject["tag"]): value is Ref => isRef(value) && vm.runtime.object(value).tag === tag
