import { createHash } from "node:crypto"
import { loadTypeScript, type TsSourceFile } from "../ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../ts-dataflow"
import { bool, equalValues, type Flow, NULL, num, textValue, UNDEF, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { lowerReplay } from "./float-program"
import { auditBranches } from "./float-reachability"
import { entryGraphs } from "./float-scope"
import { namespaceField } from "./float-class-exports"
import { directEntry } from "./float-functions"
import { factsOf } from "./float-loop"
import { beginQueries, decideFloat } from "./float-solver"
import { constOf, FALSE, literal, TRUE } from "./float-terms"
import type { AutoProofFile, AutoProofOptions, BranchEvidence } from "./types"

export type BranchInput = undefined | null | boolean | number | string | readonly BranchInput[] | { readonly [key: string]: BranchInput }

export interface BranchCase {
  readonly file: string
  readonly exportName: string
  readonly args: readonly BranchInput[]
}

/** Observed positional arguments on an executable recursive edge.
 * A different reference disproves an unchanged-argument allegation on
 * this execution. It cannot prove termination for other inputs. */
export interface RecursiveCallTrace {
  readonly location: string
  readonly column: number
  readonly arguments: readonly ("same" | "different" | "unknown" | "added" | "omitted")[]
  readonly level: "static-ir-proved" | "smt-proved"
  readonly queryDigests: readonly string[]
}
export interface BranchTrace {
  /** The exact live entry and argument graph, absent if startup did not reach it. */
  readonly invocation?: string
  readonly recursiveCalls: readonly RecursiveCallTrace[]
  readonly completion: "returned" | "threw" | "inconclusive"
  readonly caseIndex: number
  readonly reached: readonly Extract<BranchEvidence, { status: "reachable" }>[]
  readonly incomplete: readonly Extract<BranchEvidence, { status: "inconclusive" }>[]
  readonly truncated: boolean
}

const recursiveCalls = async (m: FloatModel, files: ReadonlyMap<TsSourceFile, string>) => {
  const data: RecursiveCallTrace[] = []
  for (const edge of m.recursion) {
    const sf = edge.call.getSourceFile()
    const file = files.get(sf)
    if (!file || edge.from !== edge.to || !edge.state.concrete || edge.state.gaps.size || edge.state.effects) continue
    const decision = await decideFloat(m.opts, "ts/non-termination", factsOf(edge.state, undefined, [TRUE]), TRUE, "witness")
    if (decision.status !== "sat") continue
    const pos = sf.getLineAndCharacterOfPosition(edge.call.getStart(sf))
    const args = Array.from({ length: Math.max(edge.before.length, edge.args.length) }, (_, i): RecursiveCallTrace["arguments"][number] => {
      const a = edge.before[i],
        b = edge.args[i]
      if (!a) return "added"
      if (!b) return "omitted"
      const equality = equalValues(a, b, "same")
      if (!equality) return "unknown"
      const result = constOf(equality)
      return result === true ? "same" : result === false ? "different" : "unknown"
    })
    data.push({
      location: file + ":" + (pos.line + 1),
      column: pos.character + 1,
      arguments: args,
      level: decision.level ?? "static-ir-proved",
      queryDigests: decision.digest ? [decision.digest] : [],
    })
  }
  return data
}

const classifyCompletion = async (model: FloatModel, exits: readonly Flow[]): Promise<BranchTrace["completion"]> => {
  if (!exits.length || model.exhausted || exits.some((e) => !e.state.concrete || e.state.gaps.size || e.state.effects)) return "inconclusive"
  const outcomes = new Set<Flow["completion"]>()
  for (const e of exits) {
    const decision = await decideFloat(model.opts, "ts/unreachable-or-assertion-fail", factsOf(e.state, undefined, [TRUE]), TRUE, "witness")
    if (decision.status === "sat") outcomes.add(e.completion === "next" ? "return" : e.completion)
    else if (decision.status !== "unsat") return "inconclusive"
  }
  if (outcomes.size !== 1) return "inconclusive"
  return outcomes.has("return") ? "returned" : outcomes.has("throw") ? "threw" : "inconclusive"
}

const arrayIndex = (key: string) => String(Number(key)) === key && Number.isInteger(Number(key)) && Number(key) >= 0 && Number(key) < 0xffff_ffff

// Capture caller-owned inputs before any compiler or solver await. References
// use graph-local numbers, never object names or structural equality. Each
// startup path later receives fresh heap objects with exactly these edges.
type InputRef = Value | number
type ArgumentObject = { length?: number; present?: ReadonlySet<number>; entries: [string, InputRef][] }
const capture = (args: readonly BranchInput[]) => {
  const objects: ArgumentObject[] = []
  const encoding: unknown[] = []
  const ids = new Map<object, number>()
  const lower = (item: BranchInput): InputRef => {
    // Preserve aliases, cycles, negative zero, non-finite numbers and
    // undefined without ever inspecting a user-defined serialization hook.
    if (item === null || item === undefined || typeof item === "number" || typeof item === "string" || typeof item === "boolean") {
      encoding.push([typeof item, Object.is(item, -0) ? "-0" : String(item)])
    }
    if (item === undefined) return UNDEF
    if (item === null) return NULL
    if (typeof item === "boolean") return bool(item)
    if (typeof item === "string") return textValue(item)
    if (typeof item === "number") return num(item)
    const array = Array.isArray(item)
    if (
      array &&
      (Object.getPrototypeOf(item) !== Array.prototype ||
        Object.getPrototypeOf(Array.prototype) !== Object.prototype ||
        [Array.prototype, Object.prototype].some((proto) => Object.getOwnPropertyNames(proto).some(arrayIndex)))
    )
      throw new TypeError("Branch inputs require ordinary arrays without inherited indexed properties")
    if (array && !Object.getOwnPropertyDescriptor(item, "length")?.writable) throw new TypeError("Branch inputs require writable array lengths")
    if (typeof item !== "object" || Object.getPrototypeOf(item) !== (array ? Array.prototype : Object.prototype))
      throw new TypeError("Branch inputs require plain objects, arrays or scalar values")
    const old = ids.get(item)
    if (old !== undefined) {
      encoding.push(["alias", old])
      return old
    }
    const index = objects.length
    ids.set(item, index)
    encoding.push([array ? "array" : "record", array ? item.length : null])
    const keys = Reflect.ownKeys(item)
    const present = array ? new Set(keys.flatMap((key) => (typeof key === "string" && arrayIndex(key) ? [Number(key)] : []))) : undefined
    const entries: [string, InputRef][] = []
    objects.push(array ? { length: item.length, present, entries } : { entries })
    for (const key of keys) {
      if (array && key === "length") continue
      const prop = Object.getOwnPropertyDescriptor(item, key)
      if (typeof key !== "string" || !prop?.enumerable || !("value" in prop) || !prop.writable || !prop.configurable)
        throw new TypeError("Branch inputs require ordinary enumerable data properties")
      encoding.push(["key", key])
      entries.push([key, lower(prop.value)])
    }
    encoding.push(["end"])
    return index
  }
  const roots: InputRef[] = []
  for (let i = 0; i < args.length; i++) {
    const p = Object.getOwnPropertyDescriptor(args, String(i))
    if (p && !("value" in p)) throw new TypeError("Branch arguments require data properties")
    if (!p && i in args) throw new TypeError("Branch arguments require own positions")
    roots.push(lower(p?.value))
  }
  const digest = createHash("sha256").update(JSON.stringify(encoding)).digest("hex")
  return { digest, roots, objects }
}
type PreparedCase = Pick<BranchCase, "file" | "exportName"> & ReturnType<typeof capture>
export const captureCases = (cases: readonly BranchCase[]): PreparedCase[] => cases.map(({ file, exportName, args }) => ({ file, exportName, ...capture(args) }))
export const captureSources = (files: readonly AutoProofFile[]): AutoProofFile[] =>
  files.map(({ path, code, imports }) => ({ path, code, ...(imports ? { imports: new Map(imports) } : {}) }))

export const materialize = (m: FloatModel, s: FlowState, input: PreparedCase): Value[] => {
  const objects = input.objects.map(({ length, present }) => {
    if (length === undefined) return m.allocate(s, "record", "replay object")
    const sparse = present && present.size !== length ? { dense: FALSE, slots: { end: length, present } } : {}
    return m.allocate(s, "array", "replay array", { length: literal(length), ...sparse })
  })
  const read = (ref: InputRef) => (typeof ref === "number" ? objects[ref]! : ref)
  for (const [i, node] of input.objects.entries()) {
    const obj = objects[i]!
    if (obj.kind !== "ref") throw new Error("Missing replay store")
    const fields = s.heap.edit(obj.id).fields
    for (const [key, item] of node.entries) fields.set(key, read(item))
  }
  return input.roots.map(read)
}

const resolveEntry = async (prog: DataflowProgram, file: TsSourceFile, name: string): Promise<Fn> => {
  const { checker, ts } = prog
  const mod = await checker.getSymbolAtLocation(file)
  const exp = mod && (await checker.getExportsOfModule(mod)).find((item) => item.name === name)
  const sym = exp && (exp.flags & ts.SymbolFlags.Alias ? await checker.getAliasedSymbol(exp) : exp)
  const decl = sym?.valueDeclaration
  if (decl && ts.isFunctionDeclaration(decl) && decl.body) return decl
  if (decl && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && decl.parent.flags & ts.NodeFlags.Const) {
    const expr = decl.initializer
    if (expr && (ts.isFunctionExpression(expr) || ts.isArrowFunction(expr))) return expr
  }
  if (decl && ts.isExportAssignment(decl) && (ts.isFunctionExpression(decl.expression) || ts.isArrowFunction(decl.expression))) return decl.expression
  throw new TypeError("Branch case needs an exported function with a body: " + name)
}

/** Replay supplied calls in fresh lowered module stores, without running the
 * source in the host process. Each trace establishes existence only. */
export const replayBranchInputs = async (
  files: readonly AutoProofFile[],
  cases: readonly BranchCase[],
  opts: Pick<AutoProofOptions, "signal" | "cache" | "smtTimeoutMs" | "explainBranches"> = {}
): Promise<BranchTrace[]> => {
  opts.signal?.throwIfAborted()
  return await replayCapturedInputs(captureSources(files), captureCases(cases), opts)
}

export const replayCapturedInputs = async (
  files: readonly AutoProofFile[],
  cases: readonly PreparedCase[],
  opts: Pick<AutoProofOptions, "signal" | "cache" | "smtTimeoutMs" | "explainBranches">
): Promise<BranchTrace[]> => {
  const ts = await loadTypeScript()
  if (!ts) throw new Error("TypeScript is required for branch replay")
  const program = await getOrCreateDataflowProgram(ts, files)
  const paths = new Map<TsSourceFile, string>()
  for (const file of files) {
    const sf = program.getSourceFile(file.path)
    if (sf) paths.set(sf, file.path)
  }
  const link = entryGraphs(program, [...paths.keys()])
  const options = beginQueries({ ...opts, enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]), explainBranches: opts.explainBranches ?? true })
  const traces: BranchTrace[] = []
  for (const [caseIndex, input] of cases.entries()) {
    opts.signal?.throwIfAborted()
    const file = program.getSourceFile(input.file)
    if (!file) throw new TypeError("Unknown branch entry file: " + input.file)
    const fn = await resolveEntry(program, file, input.exportName)
    const exits: Flow[] = []
    let invocation: string | undefined
    const module = (await program.checker.getSymbolAtLocation(file))!
    const model = await lowerReplay(program, await link(file), options, {
      exits,
      fn,
      async prepare(m, s) {
        if (!directEntry(ts, await namespaceField(m, s, module, input.exportName), fn)) return
        const values = materialize(m, s, input)
        invocation = JSON.stringify(input.file) + " export " + JSON.stringify(input.exportName) + " case " + caseIndex + " arguments " + input.digest
        s.notes.push(invocation)
        return values
      },
    })
    const calls = await recursiveCalls(model, paths)
    const completion = await classifyCompletion(model, exits)
    const evidence = await auditBranches(model, paths)
    opts.signal?.throwIfAborted()
    traces.push({
      caseIndex,
      ...(invocation ? { invocation } : {}),
      recursiveCalls: calls,
      completion,
      reached: evidence.filter((e) => e.status === "reachable"),
      incomplete: evidence.filter((e) => e.status === "inconclusive"),
      truncated: model.exhausted,
    })
  }
  return traces
}
