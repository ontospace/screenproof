import type { BindingName, Expression, ForOfStatement, Identifier, Node, Statement } from "../../../lang/ts"
import { unwrapExpr } from "../../../verify/ast-utils"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../../../verify/ts-dataflow/lib-source"
import { Boundary, type Site } from "../nav/model"
import { bindingMode, VM, type Frame } from "../nav/vm"
import { JavaScriptThrow, RecordValue, Scope, normal, type Evaluation, type Flow, type Value } from "../nav/values"
import type { FetchHost } from "./host"
import { OriginPart } from "./origins"
import { BodyValue, StreamIterator, StreamValue } from "./streams"
import type { FetchSchedule } from "./timing"

interface Datum {
  readonly field: "status" | "body"
  readonly response: BodyValue
}
interface Mark extends Datum {
  readonly time: number
}

/** The JS VM retains ordinary null and numeric semantics. The sidecar follows
 * known response fields through the same resolved binding cells and evaluated
 * expression nodes. It never converts a status number or a null to an object. */
export class FetchVM extends VM {
  private live: Frame | undefined
  private clock = 0
  private readonly fieldCells = new WeakMap<object, Datum>()
  private readonly sites = new WeakMap<Scope, WeakMap<Node, Mark>>()

  constructor(
    program: DataflowProgram,
    queue: FetchSchedule,
    readonly fetchHost: FetchHost,
    site: (node: Node) => Site,
    fuel: number
  ) {
    super(program, queue, fetchHost, site, fuel)
  }

  private at(frame: Frame, node: Node): Mark | undefined {
    return this.sites.get(frame.scope)?.get(node)
  }

  private project(frame: Frame, node: Node, origin: Datum): void {
    const scope = this.sites.get(frame.scope) ?? new WeakMap<Node, Mark>()
    this.sites.set(frame.scope, scope)
    scope.set(node, { ...origin, time: ++this.clock })
  }

  private async *active<T>(frame: Frame, evaluation: Evaluation<T>): Evaluation<T> {
    let value: Value
    let failure: { error: unknown } | undefined
    for (;;) {
      const saved = this.live
      this.live = frame
      let next
      try {
        next = failure === undefined ? await evaluation.next(value) : await evaluation.throw(failure.error)
      } finally {
        this.live = saved
      }
      if (next.done) return next.value
      try {
        value = yield next.value
        failure = undefined
      } catch (error) {
        failure = { error }
      }
    }
  }

  override async *eval(node: Expression, frame: Frame): Evaluation {
    const start = this.clock
    const result = yield* this.active(frame, super.eval(node, frame))
    const expr = unwrapExpr(this.ts, node)
    const alternatives = this.ts.isConditionalExpression(expr)
      ? [expr.whenTrue, expr.whenFalse]
      : this.ts.isBinaryExpression(expr) && ["=", "&&", "||", "??", ","].includes(expr.operatorToken.getText())
        ? [expr.right, expr.left]
        : [expr]
    const latest = alternatives
      .map((item) => this.at(frame, item))
      .filter((mark): mark is Mark => mark !== undefined && mark.time > start)
      .toSorted((a, b) => b.time - a.time)[0]
    if (latest !== undefined && this.represented(latest, result)) this.project(frame, node, latest)
    else this.sites.get(frame.scope)?.delete(node)
    return result
  }

  private represented(datum: Datum, value: Value): boolean {
    return datum.field === "body" ? value === null : value === datum.response.status
  }

  override async lookup(node: Identifier, frame: Frame): Promise<Value> {
    const symbol = await this.program.symbolOf(node)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    const cell = frame.scope.cell(await this.key(node))
    if (node.text === "origin" && (declaration === undefined || declaration.getSourceFile().fileName === SYNTHETIC_LIB_PATH) && cell === undefined)
      return new OriginPart(this.fetchHost.origins.location.url, this.fetchHost.origins.document)
    const value = await super.lookup(node, frame)
    const source = cell === undefined ? undefined : this.fieldCells.get(cell)
    if (source !== undefined && this.represented(source, value)) this.project(frame, node, source)
    return value
  }

  override async read(target: Value, key: string, node: Node): Promise<Value> {
    const frame = this.live
    if (frame !== undefined && target === null && key === "getReader" && (this.ts.isPropertyAccessExpression(node) || this.ts.isElementAccessExpression(node))) {
      const parent = this.at(frame, node.expression)
      if (parent?.field === "body") this.fetchHost.streams.reportStatus(parent.response, "getReader", node)
    }
    const result = await super.read(target, key, node)
    if (frame !== undefined) {
      if (target instanceof BodyValue && target.role === "Response" && ((key === "body" && result === null) || key === "status")) {
        this.project(frame, node, { field: key, response: target })
      } else this.sites.get(frame.scope)?.delete(node)
    }
    return result
  }

  override equal(left: Value, right: Value, node: Node): boolean {
    const frame = this.live
    if (frame !== undefined && this.ts.isBinaryExpression(node) && typeof left === "number" && typeof right === "number") {
      this.statusComparison(this.at(frame, node.left), right, node)
      this.statusComparison(this.at(frame, node.right), left, node)
    }
    return super.equal(left, right, node)
  }

  private statusComparison(mark: Mark | undefined, wanted: number, node: Node): void {
    if (mark?.field !== "status" || !Number.isInteger(wanted) || wanted < 100 || wanted > 599) return
    this.fetchHost.streams.reportStatusComparison(mark.response, wanted, node)
  }

  override async *bind(name: BindingName, value: Value, frame: Frame, target = frame.scope): Evaluation<void> {
    yield* this.active(frame, super.bind(name, value, frame, target))
    if (!this.ts.isIdentifier(name)) return
    const declaration = name.parent
    const source =
      this.ts.isVariableDeclaration(declaration) && declaration.initializer !== undefined
        ? this.at(frame, declaration.initializer)
        : this.ts.isBindingElement(declaration)
          ? this.at(frame, declaration)
          : undefined
    const cell = target.cell(await this.key(name))
    if (cell !== undefined) {
      if (source !== undefined && this.represented(source, value)) this.fieldCells.set(cell, source)
      else this.fieldCells.delete(cell)
    }
    const id = await this.program.symbolId(name)
    if (id !== undefined && this.fetchHost.publicCells.has(id)) this.fetchHost.expose(value, true)
  }

  override async *runStatement(node: Statement, frame: Frame): Evaluation<Flow> {
    if (!this.ts.isForOfStatement(node) || node.awaitModifier === undefined) return yield* super.runStatement(node, frame)
    await this.step(node)
    const iterable = yield* this.eval(node.expression, frame)
    const streams = this.fetchHost.streams
    if (!this.ts.isVariableDeclarationList(node.initializer) || node.initializer.declarations.length !== 1)
      throw new Boundary("The for-await assignment target is outside the projected lexical bindings.", node)
    const decl = node.initializer.declarations[0]!
    const mode = bindingMode(this, node.initializer.flags)
    const emit = (value: Value): Evaluation<Flow> => this.iterateItem(node, frame, decl.name, mode, value)
    if (Array.isArray(iterable) || typeof iterable === "string") {
      for (const item of iterable) {
        await this.step(node)
        const value = yield { promise: this.schedule.fulfilled(item), node }
        const completion = yield* emit(value)
        if (completion.kind === "break") return normal
        if (completion.kind === "return") return completion
      }
      return normal
    }
    const iterator = iterable instanceof StreamValue ? await streams.iterator(iterable, false, node) : iterable
    if (!(iterator instanceof StreamIterator)) throw new Boundary("The for-await iterator is outside the modeled stream and finite collection types.", node)
    for (;;) {
      await this.step(node)
      const next = yield { promise: await streams.iteratorNext(iterator, node), node }
      if (!(next instanceof RecordValue)) throw new Boundary("A stream iterator produced an invalid iteration record.", node)
      if (next.fields.get("done") === true) return normal
      let completion: Flow
      try {
        completion = yield* emit(next.fields.get("value"))
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
        try {
          yield { promise: await streams.iteratorReturn(iterator, undefined, node), node }
        } catch (cleanup) {
          if (!(cleanup instanceof JavaScriptThrow)) throw cleanup
        }
        throw error
      }
      if (completion.kind === "break" || completion.kind === "return") {
        yield { promise: await streams.iteratorReturn(iterator, undefined, node), node }
        return completion.kind === "break" ? normal : completion
      }
    }
  }

  private async *iterateItem(node: ForOfStatement, frame: Frame, name: BindingName, mode: "const" | "let" | "var", value: Value): Evaluation<Flow> {
    const loop = { ...frame, scope: new Scope(frame.scope) }
    await this.predeclare(name, loop.scope, mode)
    yield* this.bind(name, value, loop, mode === "var" ? loop.scope.varScope() : loop.scope)
    return yield* this.runStatement(node.statement, loop)
  }

  override async assign(node: Identifier, frame: Frame, value: Value): Promise<void> {
    await super.assign(node, frame, value)
    await this.fetchHost.assign(node, value)
    const parent = node.parent
    const source = this.ts.isBinaryExpression(parent) ? this.at(frame, parent.right) : undefined
    const cell = frame.scope.cell(await this.key(node))
    if (cell !== undefined) {
      if (source !== undefined && this.represented(source, value)) this.fieldCells.set(cell, source)
      else this.fieldCells.delete(cell)
    }
  }
}
