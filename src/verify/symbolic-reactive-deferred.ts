// Explicit two-selection model. Requests are independent Either promises.
// Evaluate the older continuation while the newer request is pending or
// after the newer response. A serial run checks that both requests actually
// deliver their data. An unsupported path never counts as a successful run.
import { isTypeOnlyImport } from "../lang/ts/compat"
import type { CycleDecision } from "./symbolic-reactive-cycle"
import type { ReactiveFunction, ReactiveObject, ReactiveProgram, ReactiveValue } from "./symbolic-reactive-program"
import {
  evaluate,
  executeReactiveFunction,
  isReactiveObject,
  isReactiveThrow,
  makeRecord,
  OpaqueReactiveExecution,
  reactiveRuntime,
  type ReactiveRuntime,
} from "./symbolic-reactive-runtime"
import { reactiveFootprint } from "./symbolic-reactive-effects"

const contains = (v: ReactiveValue, target: ReactiveValue, depth = 0): boolean =>
  v === target || (depth < 8 && isReactiveObject(v) && [...v.fields.values()].some((item) => contains(item, target, depth + 1)))

const record = (runtime: ReactiveRuntime, fields: Record<string, ReactiveValue>) => makeRecord(runtime, new Map(Object.entries(fields)), false)

const importedValues = async (program: ReactiveProgram, runtime: ReactiveRuntime, environment: Map<string, ReactiveValue>) => {
  const names = new Map<ReactiveObject, string>()
  const { ts, sf, key } = program.bindings
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || isTypeOnlyImport(stmt.importClause)) continue
    const entries = stmt.importClause?.namedBindings
    if (!entries || !ts.isNamedImports(entries)) continue
    for (const binding of entries.elements) {
      const id = await key(binding.name)
      if (!id || binding.isTypeOnly) continue
      const token = record(runtime, {})
      names.set(token, binding.name.text)
      environment.set(id, token)
    }
  }
  return names
}

// The external value is a single page. Candidate field names are taken
// from actual property projections. The interpreter must still evaluate
// each projection, append, loop condition, exit and write to expose a race.
const payloadFields = (program: ReactiveProgram) => {
  const { ts, sf } = program.bindings
  const names = new Set<string>()
  const visit = (n: import("../lang/ts").Node): void => {
    if (ts.isPropertyAccessExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "right") names.add(n.name.text)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return [...names].slice(0, 12)
}

// Do not unwind user finally blocks at a scheduler suspension.
class Pending extends OpaqueReactiveExecution {}
type Newer = "serial" | "pending" | "Right" | "Left"
interface Replay {
  readonly witness?: string
  readonly assumptions: readonly string[]
  readonly noOlderWrites: boolean
}
const stop = (why: string): never => {
  throw new OpaqueReactiveExecution(why)
}

const replay = async (program: ReactiveProgram, fn: ReactiveFunction, id: string, field: string, firstFails: boolean, newer: Newer): Promise<Replay> => {
  const environment = new Map<string, ReactiveValue>()
  const ctx = reactiveRuntime(program, environment)
  const tokens = await importedValues(program, ctx, environment)
  const assumptions = new Set<string>()
  ctx.externalLimit = (length, limit) => {
    const name = tokens.get(limit)
    if (!name || !Number.isSafeInteger(length)) return stop("Unresolved imported threshold")
    assumptions.add(`${name} > ${length}`)
    return true
  }
  for (const [key, cell] of program.cells) {
    try {
      ctx.values.set(key, await evaluate(cell.initial, ctx))
    } catch (error) {
      if (!(error instanceof OpaqueReactiveExecution)) throw error
    }
  }
  for (const [key, value] of program.shared) if (value.kind === "literal") ctx.shared.set(key, value.value)
  const selected = program.cells.get(id)!.subject
  const trace: string[] = []
  const prior = ctx.values.get(id)
  if (!ctx.values.has(id)) return stop("Unknown initial selection")
  // Model the immediate invocation as part of setup, including generation
  // increments. A request there would put this run beyond the two-request bound.
  ctx.deferredRequest = async () => stop("Request during registration")
  if (program.callbacks.find((site) => site.fn === fn)?.immediate) await executeReactiveFunction(ctx, fn, [prior, undefined])
  if (ctx.values.get(id) !== prior) return stop("Setup changed the selection")
  const earlier = prior === "A" ? "C" : "A"
  const later = "B"
  const a = record(ctx, { id: earlier })
  const b = record(ctx, { id: later })
  const result = (item: ReactiveObject) => {
    const page = makeRecord(
      ctx,
      new Map<string, ReactiveValue>([
        ["0", item],
        ["length", 1],
      ]),
      true
    )
    return record(ctx, { _tag: "Right", right: record(ctx, { [field]: page }) })
  }
  let dispatches = 0
  let firstRequest: string | undefined
  let cut: number | undefined
  let pendingStart = 0
  ctx.deferredRequest = async (name, args) => {
    const selection = ctx.values.get(id)
    if (!args.some((arg) => contains(arg, selection))) return stop("Request does not carry the current selection")
    if (++dispatches > 2) return stop("Beyond the two-request bound")
    trace.push(`${selected}=${String(selection)}, start ${name}`)
    if (dispatches === 2) {
      if (name !== firstRequest || selection !== later) return stop("Unexpected second request")
      if (newer === "pending") throw new Pending()
      if (newer === "Left") {
        trace.push(later + " resolves Left")
        return record(ctx, { _tag: "Left", left: "request failed" })
      }
      trace.push(later + " resolves Right with one " + field + " item")
      return result(b)
    }
    firstRequest = name
    if (selection !== earlier) return stop("Unexpected starting selection")
    if (newer !== "serial") {
      pendingStart = ctx.events.length
      ctx.values.set(id, later)
      try {
        await executeReactiveFunction(ctx, fn, [later, earlier])
      } catch (error) {
        if (!(error instanceof Pending)) throw error
      }
      cut = ctx.events.length
    }
    if (firstFails) {
      trace.push(earlier + " resolves Left" + (newer === "pending" ? " while " + later + " is pending" : ""))
      return record(ctx, { _tag: "Left", left: "request failed" })
    }
    trace.push(earlier + " resolves Right with one " + field + " item")
    return result(a)
  }
  ctx.values.set(id, earlier)
  await executeReactiveFunction(ctx, fn, [earlier, prior])
  if (newer === "serial") {
    const wrote = ctx.events.filter((e) => e.kind === "write" && contains(e.value, a)).map((e) => (e.kind === "write" ? e.id : ""))
    ctx.values.set(id, later)
    await executeReactiveFunction(ctx, fn, [later, earlier])
    if (!wrote.some((key) => contains(ctx.values.get(key), b))) return stop("Missing data delivery on serial path")
    cut = ctx.events.length
  }
  if (dispatches !== 2 || cut === undefined || ctx.values.get(id) !== later) return stop("No matching pair of requests")
  const writes = ctx.events.slice(cut).filter((e) => e.kind === "write")
  const summary = { assumptions: [...assumptions], noOlderWrites: writes.length === 0 }
  for (const event of writes) {
    if (!event.changed || ctx.values.get(event.id) !== event.value) continue
    const name = program.cells.get(event.id)?.subject
    const replaced = ctx.events.slice(pendingStart, cut).some((e) => e.kind === "write" && e.id === event.id && e.value === event.previous)
    if (!name || !replaced) continue
    if (newer === "pending" && firstFails && event.previous === true && event.value === false) {
      trace.push(name + ": true → false while " + later + " remains pending")
    } else if (newer === "Right" && contains(event.previous, b) && contains(event.value, a)) {
      trace.push(name + ": " + later + " → " + earlier + " with " + selected + "=" + later)
    } else continue
    return { ...summary, witness: [...assumptions, ...trace].join(" → ") }
  }
  return summary
}

export const deferredWatchDecision = async (program: ReactiveProgram, fn: ReactiveFunction): Promise<CycleDecision | undefined> => {
  const source = program.callbacks.find((site) => site.fn === fn)?.source?.body[0]
  if (source?.kind !== "return" || source.value.kind !== "signal" || !program.cells.get(source.value.id)?.stringInputs) return undefined
  const access = reactiveFootprint(program, fn)
  if (!access.operations.has("external-await") || !access.operations.has("either") || fn.params.length > 2) return undefined
  if ([...access.operations].some((op) => op !== "external-await" && op !== "either" && op !== "array-map" && op !== "array-reduce")) return undefined
  const traces = new Set<string>()
  const fields = payloadFields(program)
  const assumptions = new Set<string>()
  let complete = fields.length === 1 && program.callbacks.length === 1 && program.cells.get(source.value.id)?.initial.kind === "literal" && !access.writes.has(source.value.id)
  for (const field of fields) {
    for (const newer of ["serial", "Right", "Left", "pending"] as const) {
      for (const error of newer === "serial" ? [false] : [false, true]) {
        try {
          const r = await replay(program, fn, source.value.id, field, error, newer)
          if (r.witness) traces.add(r.witness)
          if (!r.noOlderWrites) complete = false
          for (const assumption of r.assumptions) assumptions.add(assumption)
        } catch (e) {
          if (!(e instanceof OpaqueReactiveExecution) && !isReactiveThrow(e)) throw e
          complete = false
        }
      }
    }
  }
  if (traces.size)
    return {
      status: "refuted",
      level: "bounded-model-checked",
      detail: "With two distinct selections and independently settling imported Either requests, an older watcher can overwrite the newer selection's state.",
      counterexample: [...traces].join(". "),
    }
  if (!complete) return undefined
  return {
    status: "proved",
    level: "bounded-model-checked",
    detail:
      [
        "From setup, both serial selections deliver their data. With the first request pending when the second starts, no older writes in six schedules (older Right/Left × newer pending/Right/Left). Bound: two distinct selections, independent imported Either requests, one " +
          fields[0] +
          " item per success",
        ...assumptions,
      ].join("; ") + ".",
  }
}
