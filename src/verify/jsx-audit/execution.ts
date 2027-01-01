import { flatMapAsync } from "../../lang/ts/async"
import type { Expression, Node, ParameterDeclaration, SourceFile } from "../../lang/ts"
import { encode, Terms } from "../hydration/terms"
import type { DataflowProgram } from "../ts-dataflow"
import { bindingSlot, moduleFrame, readDeclaration, readExport, readName } from "./bindings"
import { containsSites, invokeBuiltin } from "./builtins"
import type { Execution } from "./execution-types"
import { evaluateExpression } from "./expressions"
import { sourceLocation, subjectAt } from "./findings"
import { inputValue } from "./inputs"
import {
  bounded,
  done,
  EMPTY_PROPS,
  heap,
  modelGap,
  opaque,
  path,
  select,
  slot,
  thrown,
  UNDEFINED,
  unknownEffects,
  type Gap,
  type Model,
  type Path,
  type State,
  type Value,
} from "./model"
import { allocateRecord, bindPattern, readArray, recordFromArray } from "./properties"
import { collectSites, exportSymbols, factoryCarriers, importsOf, localSource } from "./source-index"
import { mutableDependencies, sharedProjection } from "./shared-state"
import { statement, statements, type Completion } from "./statements"

interface Bounds {
  readonly maxStates?: number
  readonly signal?: AbortSignal
}

const MAX_STEPS = 75_000
const MAX_CALL_DEPTH = 24
const MAX_SHARED_CALLS = 4

const positiveLimit = (value: number | undefined, fallback: number): number =>
  value !== undefined && Number.isSafeInteger(value) && value > 0 ? Math.min(value, fallback) : fallback

export const makeModel = (program: DataflowProgram, sources: readonly SourceFile[], files: ReadonlySet<string>, options: Bounds, collectImports: boolean): Model => {
  const { ts } = program
  const candidates = new Map<SourceFile, readonly Node[]>()
  const importSites = new Map<SourceFile, readonly Node[]>()
  const factories = factoryCarriers(ts, sources, files)
  for (const source of sources) {
    const sites = collectSites(ts, source, factories.has(source))
    if (sites.elements.length) candidates.set(source, sites.elements)
    if (collectImports && sites.dynamicImports.length) importSites.set(source, sites.dynamicImports)
  }
  return {
    program,
    terms: new Terms(),
    maxPaths: positiveLimit(options.maxStates, 256),
    maxSteps: MAX_STEPS,
    ...(options.signal ? { signal: options.signal } : {}),
    files,
    observed: { elements: new Map(), imports: [], gaps: [] },
    candidates,
    importSites,
    moduleFrames: new Map(),
    jsxText: new Map(),
    approximateInputs: new Map(),
    steps: 0,
  }
}

const initialState = (model: Model, file: SourceFile): State => ({
  slots: new Map(),
  heap: new Map(),
  modules: new Map(),
  conditions: [],
  entryTrace: [],
  frame: moduleFrame(model, file),
  nextId: 1,
})

const restoreFrame = (caller: State, branch: Path): Path => path({ ...branch.state, frame: caller.frame }, branch.value)

export class SourceExecution implements Execution {
  private capped = false
  constructor(readonly model: Model) {}

  start(file: SourceFile): State {
    this.model.steps = 0
    this.capped = false
    return initialState(this.model, file)
  }

  async evaluate(state: State, node: Expression): Promise<Path[]> {
    if (this.model.signal?.aborted || ++this.model.steps > this.model.maxSteps) {
      const reason = this.model.signal?.aborted ? "Source execution was cancelled." : `Execution exceeded the ${this.model.maxSteps}-step bound.`
      if (!this.capped) modelGap(this.model, node, reason, state)
      this.capped = true
      return done(state, thrown(reason))
    }
    const { ts } = this.model.program
    const parent = node.parent
    const continues = parent !== undefined && ts.isOptionalChain(parent) && parent.expression === node
    const paths = await evaluateExpression(this, state, node)
    return bounded(this.model, node, continues ? paths : paths.map((next) => (next.value.kind === "optional-short" ? path(next.state, UNDEFINED) : next)))
  }

  async load(state: State, file: SourceFile): Promise<Path[]> {
    if (state.modules.has(file.fileName)) return done(state, UNDEFINED)
    const original = state.frame
    const frame = moduleFrame(this.model, file)
    const start = { ...state, frame, modules: new Map(state.modules).set(file.fileName, "loading" as const) }
    let paths = done(start, UNDEFINED)
    const { ts } = this.model.program
    for (const imported of importsOf(ts, file)) {
      const target = localSource(this.model, file, imported.specifier)
      if (target)
        paths = bounded(this.model, imported.at, await flatMapAsync(paths, async (entry) => (entry.value.kind === "throw" ? [entry] : await this.load(entry.state, target))))
    }
    for (const node of file.statements) {
      paths = bounded(
        this.model,
        node,
        await flatMapAsync(paths, async (entry) => {
          if (entry.value.kind === "throw") return [entry]
          if (ts.isExportAssignment(node))
            return (await this.evaluate(entry.state, node.expression)).map((value) =>
              value.value.kind === "throw" ? value : path(slot(value.state, `export:${file.fileName}:${node.pos}`, value.value), UNDEFINED)
            )
          return (await statement(this, entry.state, node)).map((result) => {
            const status = result.value
            if (status.kind === "next") return path(result.state, UNDEFINED)
            if (status.kind === "throw") return path(result.state, status.value.kind === "throw" ? status.value : thrown("A module initializer throws."))
            return path(result.state, thrown("Module initialization could not reach its normal exit."))
          })
        })
      )
    }
    return paths.map((entry) => path({ ...entry.state, frame: original, modules: new Map(entry.state.modules).set(file.fileName, "loaded") }, entry.value))
  }

  private unmodeledCall(state: State, callee: Value, args: readonly Value[], at: Node, receiver?: Value): Path[] {
    const reason = callee.kind === "opaque" ? callee.reason : "Call target has no modeled runtime implementation."
    let next = state
    const visited = new Set<number>()
    const havoc = (value: Value): void => {
      if (value.kind === "function" && containsSites(this, value.fn)) modelGap(this.model, value.fn, "Unmodeled call can schedule or invoke a callback with audit sites.", state)
      if (value.kind !== "record" || visited.has(value.id)) return
      visited.add(value.id)
      const props = next.heap.get(value.id)
      for (const field of props?.fields.values() ?? []) havoc(field.value)
      next = heap(next, value.id, { ...EMPTY_PROPS, open: { node: at, value: opaque("A call may mutate the escaped object.") } })
    }
    for (const value of receiver ? [...args, receiver] : args) havoc(value)
    const uncertainty = unknownEffects(next, reason)
    return [...done(uncertainty, opaque(reason)), ...done(uncertainty, thrown(`Unmodeled call can throw: ${reason}`))]
  }

  private async parameter(state: State, parameter: ParameterDeclaration, value: Value): Promise<Path[]> {
    const start = value.kind === "undefined" && parameter.initializer ? await this.evaluate(state, parameter.initializer) : done(state, value)
    return await flatMapAsync(start, async (entry) => await bindPattern(this, entry.state, parameter.name, entry.value))
  }

  async invoke(state: State, callee: Value, args: readonly Value[], at: Node, receiver?: Value): Promise<Path[]> {
    const failed = args.find((value) => value.kind === "throw")
    if (failed) return done(state, failed)
    if (callee.kind === "throw") return done(state, callee)
    if (callee.kind === "builtin") return (await invokeBuiltin(this, state, callee, args, at)) ?? this.unmodeledCall(state, callee, args, at, receiver)
    if (callee.kind === "opaque" || callee.kind === "input-record") return this.unmodeledCall(state, callee, args, at, receiver)
    if (callee.kind !== "function") return done(state, thrown("Call target is not a function."))
    const { fn } = callee
    const { ts } = this.model.program
    if (state.frame.depth >= MAX_CALL_DEPTH || !fn.body || fn.asteriskToken) {
      const reason = `Invocation lacks a modeled function body, is a generator, or exceeds ${MAX_CALL_DEPTH} calls.`
      modelGap(this.model, fn, reason, state)
      return this.unmodeledCall(state, opaque(reason), args, at, receiver)
    }
    const frame = { id: state.nextId, depth: state.frame.depth + 1, fn, closure: callee.frame, file: fn.getSourceFile() }
    let start = { ...state, frame, nextId: state.nextId + 1 }
    if (receiver && !ts.isArrowFunction(fn)) start = { ...start, slots: new Map(start.slots).set(`this:${frame.id}`, receiver) }
    if (ts.isFunctionExpression(fn) && fn.name) {
      const key = await bindingSlot(this.model, start, fn.name)
      if (key) start = { ...start, slots: new Map(start.slots).set(key, callee) }
    }
    let bound = done(start, UNDEFINED)
    for (const [i, parameter] of fn.parameters.entries()) {
      bound = bounded(
        this.model,
        parameter,
        await flatMapAsync(bound, async (prior) => {
          if (prior.value.kind === "throw") return [prior]
          if (parameter.dotDotDotToken) {
            const rest = recordFromArray(prior.state, args.slice(i), parameter)
            return await bindPattern(this, rest.state, parameter.name, rest.value)
          }
          return await this.parameter(prior.state, parameter, args[i] ?? UNDEFINED)
        })
      )
    }
    const body = fn.body
    const outputs = bounded(
      this.model,
      at,
      await flatMapAsync(bound, async (parameters) => {
        if (parameters.value.kind === "throw") return [parameters]
        if (!ts.isBlock(body)) return await this.evaluate(parameters.state, body)
        return (await statements(this, parameters.state, body.statements)).map((end) => this.completeFunction(end))
      })
    )
    if (ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) {
      // A caller sees a promise even when this async function returns a literal.
      return outputs.map((result) => restoreFrame(state, path(result.state, opaque("Async return values require a promise and scheduler model."))))
    }
    return outputs.map((result) => restoreFrame(state, result))
  }

  private completeFunction(end: Path<Completion>): Path {
    const { state, value } = end
    if (value.kind === "return") return path(state, value.value)
    if (value.kind === "throw") return path(state, value.value.kind === "throw" ? value.value : thrown("A reachable explicit throw terminated this invocation."))
    if (value.kind === "stop") return path(state, thrown("Execution could not reach a modeled function exit."))
    return path(state, UNDEFINED)
  }

  async entryArguments(state: State, target: Extract<Value, { kind: "function" }>, round = 0): Promise<Path<Value[]>[]> {
    const fn = target.fn
    const { checker } = this.model.program
    let paths = done<Value[]>(state, [])
    for (const [i, parameter] of fn.parameters.entries()) {
      const type = await checker.getTypeAtLocation(parameter)
      const label = `argument ${i + 1} (${parameter.name.getText()}) at ${parameter.getSourceFile().fileName}:${parameter.getStart()} call ${round + 1}`
      paths = bounded(
        this.model,
        parameter,
        await flatMapAsync(paths, async (prior) => {
          const declared = async (current: State) => await inputValue(this.model, current, type, label)
          const items = parameter.initializer
            ? await select(prior.state, this.model.terms.variable("Bool", `${label} omitted`), async (yes) => done(yes, UNDEFINED), declared)
            : await declared(prior.state)
          return items.map((item) => path(item.state, [...prior.value, item.value]))
        })
      )
    }
    return paths
  }

  async render(state: State, value: Value, at: Node, depth = 0): Promise<void> {
    if (depth > MAX_CALL_DEPTH) {
      modelGap(this.model, at, `Component expansion exceeded ${MAX_CALL_DEPTH} levels.`, state)
      return
    }
    const array = readArray(state, value)
    if (array) {
      for (const item of array) await this.render(state, item, at, depth + 1)
      return
    }
    if (value.kind !== "element") return
    const { target, props, node } = value
    if (target.kind === "function") {
      const fields = new Map(props.fields)
      fields.delete("key")
      const actual = allocateRecord(state, { ...props, fields })
      for (const child of await this.invoke(actual.state, target, [actual.value], node)) await this.render(child.state, child.value, node, depth + 1)
      return
    }
    if (target.kind === "builtin" && target.name === "react.lazy.component" && target.receiver) {
      await this.invoke(state, target.receiver, [], node)
      return
    }
    for (const [name, field] of props.fields) {
      if (!name.startsWith("on") || field.value.kind !== "function" || !containsSites(this, field.value.fn)) continue
      for (const entry of await this.entryArguments(state, field.value)) await this.invoke(entry.state, field.value, entry.value, field.node)
    }
    for (const child of value.children) await this.render(state, child, node, depth + 1)
  }

  private async publicEntries(state: State, file: SourceFile): Promise<Path[]> {
    const { ts } = this.model.program
    const entries = await flatMapAsync(await exportSymbols(this.model, file), async ({ name }) => await readExport(this.model, state, file, name))
    if (!ts.isExternalModule(file)) {
      for (const stmt of file.statements) {
        if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) entries.push(...(await readDeclaration(this.model, state, stmt, stmt)))
        if (!ts.isVariableStatement(stmt)) continue
        for (const declaration of stmt.declarationList.declarations) {
          if (ts.isIdentifier(declaration.name)) entries.push(...(await readName(this.model, state, declaration.name)))
        }
      }
    }
    return entries
  }

  private async callPublicEntries(state: State, file: SourceFile, round: number): Promise<Path[]> {
    const exports = await this.publicEntries(state, file)
    for (const dependency of mutableDependencies(this.model, state)) {
      const source = this.model.program.getSourceFile(dependency)
      if (source) exports.push(...(await this.publicEntries(state, source)))
    }
    const functions = new Set<string>()
    const records = new Set<number>()
    const returned: Path[] = []
    const visit = async (entry: Path, receiver?: Value): Promise<void> => {
      const target = entry.value
      if (target.kind === "function") {
        if (!target.fn.body || functions.has(target.id)) return
        functions.add(target.id)
        for (const args of await this.entryArguments(entry.state, target, round)) {
          const frame = { ...args.state, entryTrace: [...args.state.entryTrace, subjectAt(sourceLocation(target.fn))] }
          for (const result of await this.invoke(frame, target, args.value, target.fn, receiver)) {
            await this.render(result.state, result.value, target.fn)
            returned.push(result)
          }
        }
      } else if (target.kind === "element") await this.render(entry.state, target, target.node)
      else if (target.kind === "builtin" && target.name === "react.lazy.component" && target.receiver?.kind === "function") {
        returned.push(...(await this.invoke(entry.state, target.receiver, [], target.receiver.fn)))
      } else if (target.kind === "record" && !records.has(target.id)) {
        records.add(target.id)
        for (const field of entry.state.heap.get(target.id)?.fields.values() ?? []) await visit(path(entry.state, field.value), target)
      }
    }
    for (const entry of exports) await visit(entry)
    return returned
  }

  async auditRoot(file: SourceFile): Promise<void> {
    const roots = await this.load(this.start(file), file)
    for (const loaded of roots) {
      if (loaded.value.kind === "throw") {
        if (loaded.value.reason.startsWith("Module initialization could not")) modelGap(this.model, file, loaded.value.reason, loaded.state)
        continue
      }
      let active = [loaded.state]
      const visited = new Set<string>()
      for (let round = 0; round < MAX_SHARED_CALLS && active.length; round++) {
        const candidates: Path[] = []
        for (const current of active) {
          const before = sharedProjection(current)
          const prior = JSON.stringify([before, current.conditions.map(encode)])
          if (visited.has(prior)) continue
          visited.add(prior)
          candidates.push(...(await this.callPublicEntries(current, file, round)).filter((after) => sharedProjection(after.state) !== before))
        }
        active = bounded(this.model, file, candidates).map((result) => result.state)
      }
      for (const unfinished of active) modelGap(this.model, file, `Public calls can still change shared module state after ${MAX_SHARED_CALLS} modeled invocations.`, unfinished)
    }
  }
}

export const propagateAuditRoots = (model: Model, sources: readonly SourceFile[]): ReadonlySet<SourceFile> => {
  const { ts } = model.program
  const roots = new Set([...model.candidates.keys(), ...model.importSites.keys()])
  const importers = new Map<SourceFile, Set<SourceFile>>()
  for (const file of sources)
    for (const { specifier } of importsOf(ts, file)) {
      const target = localSource(model, file, specifier)
      if (!target) continue
      const files = importers.get(target) ?? new Set<SourceFile>()
      files.add(file)
      importers.set(target, files)
    }
  for (const root of roots) for (const importer of importers.get(root) ?? []) roots.add(importer)
  return roots
}

export const gapTouchesSites = (gap: Gap, sites: ReadonlyMap<SourceFile, readonly Node[]>): boolean => {
  if (sites.has(gap.file)) return true
  const root = gap.state?.frame.file
  return root !== undefined && sites.has(root)
}
