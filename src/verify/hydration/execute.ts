import { flatMapAsync, forEachAsync } from "../../lang/ts/async"
import type { BindingName, Expression, FunctionLikeDeclaration, Node, ParameterDeclaration } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { runBuiltin } from "./builtins"
import { representative } from "./arrays"
import { evaluateExpression } from "./expressions"
import { executeStatements } from "./statements"
import {
  allocate,
  attachIssue,
  branch,
  cap,
  isCollection,
  isError,
  isMissing,
  isOpaque,
  opaque,
  scalar,
  select,
  slot,
  sourceSite,
  UNDEFINED,
  valueConstant,
  writeMember,
  type Branch,
  type RenderContext,
  type RenderState,
  type Value,
} from "./render-ir"
import { arrayItems, arrayLength, getInputProperty, materialize, method, objectFields } from "./render-values"
import { allocateFunction, bindingKey, browserProperty, moduleMember } from "./scope"
import { integerGreater, intToNumber, literal, op } from "./terms"

export class Execution {
  constructor(readonly ctx: RenderContext) {}

  withContext(contextValues: ReadonlyMap<string, Value>): Execution {
    return new Execution({ ...this.ctx, contextValues })
  }

  async evaluate(state: RenderState, node: Expression): Promise<Branch<Value>[]> {
    const { ts } = this.ctx.program
    const expression = unwrapExpr(ts, node)
    if (expression === this.ctx.containerLookup) {
      // The renderer owns this handle. Reads through it in the user view
      // require a DOM model, even though looking up the container is pure.
      return [branch(state, opaque(expression, "The render reads the host container."))]
    }
    const values = await evaluateExpression(this, state, expression)
    const continues = node === expression && node.parent !== undefined && ts.isOptionalChain(node.parent) && node.parent.expression === node
    return cap(
      this.ctx,
      node,
      await flatMapAsync(values, async (b) => await materialize(this.ctx, b.state, b.value.tag === "optional-short" && !continues ? UNDEFINED : b.value, expression))
    )
  }

  async arguments(state: RenderState, nodes: readonly Expression[], at: Node): Promise<Branch<readonly Value[]>[]> {
    const { ts } = this.ctx.program
    let results: Branch<readonly Value[]>[] = [branch(state, [])]
    for (const node of nodes) {
      results = cap(
        this.ctx,
        at,
        await flatMapAsync(results, async (prior) => {
          if (prior.value.some(isError)) return [prior]
          if (!ts.isSpreadElement(node)) {
            return (await this.evaluate(prior.state, node)).map((next) => branch(next.state, [...prior.value, next.value]))
          }
          return (await this.evaluate(prior.state, node.expression)).map((next) =>
            branch(next.state, [
              ...prior.value,
              ...(next.value.tag === "array" ? arrayItems(next.state, next.value).map((item) => item ?? UNDEFINED) : [opaque(node, "Dynamic argument spread is not modeled.")]),
            ])
          )
        })
      )
    }
    return results
  }

  function(state: RenderState, node: FunctionLikeDeclaration): Branch<Value> {
    return allocateFunction(this, state, node)
  }

  async invoke(state: RenderState, fn: Value, args: readonly Value[], site: Node, thisValue?: Value): Promise<Branch<Value>[]> {
    if (isError(fn) || isOpaque(fn)) return [branch(state, fn)]
    const thrown = args.find(isError)
    if (thrown) return [branch(state, thrown)]
    if (fn.tag === "builtin") return await runBuiltin(this, state, fn, args, site)
    if (fn.tag !== "function") return [branch(state, opaque(site, "Cannot resolve a callable render value."))]
    const { ts } = this.ctx.program
    if (!fn.declaration.body || fn.declaration.asteriskToken || ts.getCombinedModifierFlags(fn.declaration) & ts.ModifierFlags.Async) {
      return [branch(state, opaque(site, "Async, generator, or declaration-only render calls are not modeled."))]
    }
    let depth = 0
    for (let frame: RenderState["frame"] | undefined = state.frame; frame; frame = frame.caller) depth++
    if (depth >= 24 || state.invocations >= 256) return [branch(state, opaque(site, "Render call limit exceeded."))]
    const count = state.invocations + 1
    const frame = { id: `call:${sourceSite(fn.declaration).key}:${count}`, caller: fn.closure, fn: fn.declaration }
    const start = { ...state, frame, invocations: count }
    const dynamicThis = fn.boundThis ?? thisValue
    const withThis = dynamicThis ? slot(start, `${frame.id}:this`, dynamicThis) : start
    let parameters = [branch(withThis, UNDEFINED)]
    await forEachAsync(fn.declaration.parameters, async (parameter, i) => {
      parameters = cap(
        this.ctx,
        parameter,
        await flatMapAsync(parameters, async (prior) => {
          if (isError(prior.value)) return [prior]
          if (parameter.dotDotDotToken) {
            const reference = allocate(this.ctx, prior.state, parameter)
            return await this.bind(reference.state, parameter.name, { tag: "array", ref: reference.value, items: args.slice(i) })
          }
          return await this.bindParameter(prior.state, parameter, args[i] ?? UNDEFINED)
        })
      )
    })
    const body = fn.declaration.body
    return cap(
      this.ctx,
      site,
      await flatMapAsync(parameters, async ({ state: ready, value }) => {
        if (isError(value)) return [branch({ ...ready, frame: state.frame }, value)]
        const completed = ts.isBlock(body)
          ? (await executeStatements(this, ready, body.statements)).map((result) =>
              branch(result.state, result.value.kind === "return" || result.value.kind === "throw" ? result.value.value : UNDEFINED)
            )
          : await this.evaluate(ready, body)
        return completed.map((done) => branch({ ...done.state, frame: state.frame }, done.value))
      })
    )
  }

  async bindParameter(state: RenderState, declaration: ParameterDeclaration, value: Value): Promise<Branch<Value>[]> {
    const args = declaration.initializer !== undefined && value.tag === "undefined" ? await this.evaluate(state, declaration.initializer) : [branch(state, value)]
    return await flatMapAsync(args, async (arg) => await this.bind(arg.state, declaration.name, arg.value))
  }

  async bind(state: RenderState, name: BindingName, value: Value): Promise<Branch<Value>[]> {
    const { ts } = this.ctx.program
    if (isError(value)) return [branch(state, value)]
    if (ts.isIdentifier(name)) {
      const id = await bindingKey(this.ctx, state.frame, name)
      return [branch(id ? slot(state, id, value) : attachIssue(state, sourceSite(name), "Cannot resolve binding declaration."), UNDEFINED)]
    }
    let results: Branch<Value>[] = [branch(state, UNDEFINED)]
    const handled = new Set<string>()
    for (const [index, item] of name.elements.entries()) {
      if (ts.isOmittedExpression(item)) continue
      results = cap(
        this.ctx,
        item,
        await flatMapAsync(results, async (prior) => {
          if (isError(prior.value)) return [prior]
          if (item.dotDotDotToken) {
            const reference = allocate(this.ctx, prior.state, item)
            if (ts.isArrayBindingPattern(name) && value.tag === "array") {
              return await this.bind(reference.state, item.name!, {
                tag: "array",
                ref: reference.value,
                items: arrayItems(reference.state, value)
                  .slice(index)
                  .map((entry) => entry ?? UNDEFINED),
              })
            }
            if (ts.isObjectBindingPattern(name) && value.tag === "object" && !value.input) {
              return await this.bind(reference.state, item.name!, {
                tag: "object",
                ref: reference.value,
                fields: new Map([...objectFields(prior.state, value)].filter(([key]) => !handled.has(key))),
              })
            }
            return await this.bind(prior.state, item.name!, opaque(item, "Destructuring rest requires an exact array or record."))
          }
          const prop = item.propertyName ?? item.name!
          const key = ts.isArrayBindingPattern(name) ? String(index) : ts.isIdentifier(prop) || ts.isStringLiteral(prop) || ts.isNumericLiteral(prop) ? prop.text : undefined
          if (key === undefined) return await this.bind(prior.state, item.name!, opaque(item, "Computed binding property is not modeled."))
          handled.add(key)
          return await flatMapAsync(
            await this.member(prior.state, value, key, item),
            async (read) =>
              await flatMapAsync(await materialize(this.ctx, read.state, read.value, item), async (material) => {
                const initialized = material.value.tag === "undefined" && item.initializer ? await this.evaluate(material.state, item.initializer) : [material]
                return await flatMapAsync(initialized, async (initial) => await this.bind(initial.state, item.name!, initial.value))
              })
          )
        })
      )
    }
    return results
  }

  async assign(state: RenderState, target: Expression, value: Value): Promise<Branch<Value>[]> {
    const { ts } = this.ctx.program
    if (isError(value)) return [branch(state, value)]
    const node = unwrapExpr(ts, target)
    if (ts.isIdentifier(node)) {
      const id = await bindingKey(this.ctx, state.frame, node)
      if (id && state.slots.has(id)) {
        const declaration = (await this.ctx.program.symbolOf(node))?.valueDeclaration
        if (declaration && ts.isVariableDeclaration(declaration) && declaration.parent.flags & ts.NodeFlags.Const) {
          return [branch(state, { tag: "error", site: sourceSite(node), message: "Assignment to a constant binding." })]
        }
        const next = slot(state, id, value)
        if ((!state.initializingModule && this.ctx.purpose === "cost" && id.startsWith("module:")) || (state.arrayIteration && !id.startsWith(state.frame.id + ":"))) {
          return [branch(attachIssue(next, sourceSite(node), "An assignment changes shared state across render executions or array iterations."), value)]
        }
        return [branch(next, value)]
      }
    }
    return [branch(attachIssue(state, sourceSite(node), "Assignment target could not be lowered."), value)]
  }

  assignMember(state: RenderState, target: Value, name: string, at: Node, value: Value): Branch<Value> {
    if (isError(value)) return branch(state, value)
    if (isError(target)) return branch(state, target)
    if (
      target.tag === "object" &&
      !target.input &&
      name !== "__proto__" &&
      !state.arrayIteration &&
      (this.ctx.purpose !== "cost" || state.initializingModule || (!target.ref.startsWith("module:") && !target.ref.startsWith("hook:")))
    ) {
      return branch(writeMember(state, target.ref, name, value), value)
    }
    if (
      target.tag === "array" &&
      !target.ref.startsWith("input:") &&
      !state.arrayIteration &&
      /^(?:0|[1-9][0-9]*)$/.test(name) &&
      (this.ctx.purpose !== "cost" || state.initializingModule || (!target.ref.startsWith("module:") && !target.ref.startsWith("hook:")))
    ) {
      const index = Number(name)
      if (index < 128) {
        const length = Math.max(arrayItems(state, target).length, index + 1)
        const next = writeMember(state, target.ref, name, value)
        return branch(writeMember(next, target.ref, "length", scalar(literal(length))), value)
      }
    }
    return branch(attachIssue(state, sourceSite(at), "Member assignment may change shared, externally supplied, or repeated state."), value)
  }

  async member(state: RenderState, value: Value, key: string, at: Node): Promise<Branch<Value>[]> {
    if (isOpaque(value) || isError(value)) return [branch(state, value)]
    if (isMissing(value)) return [branch(state, { tag: "error", site: sourceSite(at), message: `Cannot read ${key} of ${value.tag}.` })]
    if (value.tag === "object") return [branch(state, objectFields(state, value).get(key) ?? (await getInputProperty(this.ctx, value, key, at)))]
    if (isCollection(value)) {
      if (key === "length")
        return [
          branch(
            state,
            value.tag === "mapped-array" && value.flat
              ? opaque(at, "The flattened map length depends on the contents of the returned arrays.")
              : scalar(intToNumber(arrayLength(state, value)))
          ),
        ]
      if (/^(?:0|[1-9][0-9]*)$/.test(key)) {
        const index = Number(key)
        if (index >= 0xffffffff) return [branch(state, UNDEFINED)]
        if (value.tag === "array") return [branch(state, arrayItems(state, value)[index] ?? UNDEFINED)]
        if (value.tag === "input-array") {
          const atIndex = literal(BigInt(index))
          return await select(
            state,
            integerGreater(value.length, atIndex),
            async (inside) => await representative(this, value, atIndex, inside, at),
            async (outside) => [branch(outside, UNDEFINED)]
          )
        }
        return [branch(state, opaque(at, "Indexing a symbolic mapped result needs callback projection."))]
      }
      // Negative and fractional remainders name ordinary properties, not
      // elements. Closed array literals have no such own properties and the
      // modeled writes only accept indices. Keep symbolic input objects open.
      if (value.tag === "array" && String(Number(key)) === key) return [branch(state, UNDEFINED)]
      return [branch(state, method(value, key))]
    }
    if (value.tag === "builtin") {
      if (value.name.startsWith("module:")) return await moduleMember(this, state, value.name, key, at)
      if (value.name === "globalThis") {
        const browser = browserProperty(this, state, key, at)
        if (browser) return [browser]
        if (["Math", "Date", "Intl", "crypto", "performance", "String", "Number", "Object", "Array", "Boolean", "JSON"].includes(key))
          return [branch(state, { tag: "builtin", name: key })]
      }
      if (value.name.startsWith("browser.")) {
        const name = `${value.name}.${key}`
        if (value.name === "browser.window") {
          const same = browserProperty(this, state, key, at)
          if (same) return [same]
        }
        if (value.name === "browser.document" && key === "title") return [branch(state, scalar(this.ctx.terms.variable("String", name, { world: this.ctx.world })))]
        if (value.name === "browser.window" && ["innerWidth", "innerHeight", "outerWidth", "outerHeight", "screenX", "screenY"].includes(key)) {
          return [branch(state, scalar(intToNumber(this.ctx.terms.variable("Int", name, { world: this.ctx.world, range: [0, 4_294_967_295] }))))]
        }
        if (value.name === "browser.navigator" && ["language", "userAgent", "platform"].includes(key)) {
          return [branch(state, scalar(this.ctx.terms.variable("String", name, { world: this.ctx.world })))]
        }
        return [branch(state, { tag: "builtin", name })]
      }
      return [branch(state, { tag: "builtin", name: `${value.name}.${key}` })]
    }
    if (value.tag === "context" && key === "Provider") return [branch(state, { tag: "provider", context: value })]
    if (value.tag === "scalar" && value.term.sort === "String" && key === "length") {
      return [branch(state, scalar(intToNumber(op("Int", "str.len", (v) => BigInt((v as string).length), value.term))))]
    }
    if (value.tag === "date" || value.tag === "formatter" || value.tag === "scalar") return [branch(state, method(value, key))]
    return [branch(state, opaque(at, `Member ${key} is outside the modeled runtime object.`))]
  }

  resolveThis(state: RenderState, at: Node): Branch<Value> {
    for (let frame: RenderState["frame"] | undefined = state.frame; frame; frame = frame.caller) {
      const known = state.slots.get(`${frame.id}:this`)
      if (known) return branch(state, known)
      if (frame.fn && !this.ctx.program.ts.isArrowFunction(frame.fn)) break
    }
    return branch(state, opaque(at, "Dynamic this binding is not modeled."))
  }
}

export const propertyKey = (value: Value): string | undefined => {
  const known = valueConstant(value)
  return typeof known === "string" || typeof known === "number" ? String(known) : undefined
}

export const readObjectFields = (state: RenderState, values: Value): ReadonlyMap<string, Value> | undefined => {
  if (isMissing(values)) return new Map()
  if (values.tag === "object" && !values.input) return objectFields(state, values)
  if (values.tag === "array") return new Map(arrayItems(state, values).flatMap((value, i) => (value === undefined ? [] : [[String(i), value]])))
  return undefined
}
