import { forEachChildAsync, mapAsync } from "../../../lang/ts/async"
import type { Node, SourceFile } from "../../../lang/ts"
import type { SourceBatch } from "../../../standard/define"
import { resolveLocalTsImport } from "../../../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { finishEmitter } from "./emitter"
import { finishFiles, fsMethod } from "./filesystem"
import { builtinModule } from "./host"
import { describeInput, entryInputs } from "./inputs"
import { ALS, Choice, EMITTER, FILE, Opaque, RuntimeThrow, STREAM, TICK, callable, isRef, point, type Issue, type Observation, type Rule } from "./model"
import { Modules, type Source } from "./modules"
import { finishPipes } from "./pipes"
import { processMethods } from "./process"
import { Runtime, describe } from "./runtime"
import { drain, runCode, startAsync } from "./scheduler"

interface Candidate {
  readonly rule: Rule
  readonly node: Node
}

interface Inventory {
  readonly available: Set<Rule>
  readonly candidates: readonly Candidate[]
  readonly dependencies: readonly string[]
  readonly exports: ReadonlyMap<string, Node>
}

interface Work {
  readonly source: Source
  readonly entry?: { readonly name: string; readonly node: Node }
  readonly candidates: readonly Candidate[]
}

const moduleRules = (module: string): readonly Rule[] => {
  switch (module) {
    case "process":
      return [TICK]
    case "events":
      return [EMITTER, STREAM]
    case "net":
      return [EMITTER, STREAM]
    case "stream":
    case "stream/promises":
      return [EMITTER, STREAM]
    case "async_hooks":
      return [ALS]
    case "fs":
    case "fs/promises":
      return [FILE, STREAM, EMITTER]
    case "child_process":
      return [FILE]
    default:
      return []
  }
}

const ruleForMember = (name: string): readonly Rule[] => {
  if (name === "nextTick") return [TICK]
  if (name === "getStore" || name === "runInAsyncScope") return [ALS]
  if (["emit", "on", "once", "addListener", "prependListener", "prependOnceListener", "connect", "destroy", "createConnection"].includes(name)) return [EMITTER]
  if (["write", "pipe", "pipeline"].includes(name)) return [STREAM]
  if (fsMethod(name) || processMethods.has(name)) return [FILE]
  return []
}

const inventoryOf = async (program: DataflowProgram, ast: SourceFile): Promise<Inventory> => {
  const { ts } = program
  const dependencies: string[] = []
  const available = new Set<Rule>()
  const exports = new Map<string, Node>()
  const candidates: Candidate[] = []
  const importApi = new Map<import("../../../lang/ts").Symbol, string>()
  const noteModule = (text: string): void => {
    const module = builtinModule(text)
    if (module === undefined) dependencies.push(text)
    else for (const rule of moduleRules(module)) available.add(rule)
  }
  for (const stmt of ast.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteralLike(stmt.moduleSpecifier)) {
      noteModule(stmt.moduleSpecifier.text)
      const named = stmt.importClause?.namedBindings
      if (named !== undefined && ts.isNamedImports(named) && builtinModule(stmt.moduleSpecifier.text) !== undefined) {
        for (const element of named.elements) {
          const symbol = await program.checker.getSymbolAtLocation(element.name)
          if (symbol !== undefined) importApi.set(symbol, element.propertyName?.text ?? element.name.text)
        }
      }
    } else if (ts.isImportEqualsDeclaration(stmt) && ts.isExternalModuleReference(stmt.moduleReference)) {
      const specifier = stmt.moduleReference.expression
      if (specifier !== undefined && ts.isStringLiteralLike(specifier)) noteModule(specifier.text)
    } else if (ts.isExportDeclaration(stmt)) {
      if (stmt.moduleSpecifier !== undefined && ts.isStringLiteralLike(stmt.moduleSpecifier)) noteModule(stmt.moduleSpecifier.text)
      if (stmt.exportClause !== undefined && ts.isNamedExports(stmt.exportClause))
        for (const name of stmt.exportClause.elements) if (!name.isTypeOnly) exports.set(name.name.text, name)
    } else if (ts.isExportAssignment(stmt)) exports.set("default", stmt.expression)
    if (!(ts.canHaveModifiers(stmt) && ts.getModifiers(stmt)?.some((token) => token.kind === ts.SyntaxKind.ExportKeyword))) continue
    if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined)
      exports.set((ts.getCombinedModifierFlags(stmt) & ts.ModifierFlags.Default) !== 0 ? "default" : (stmt.name?.text ?? "default"), stmt)
    if (ts.isVariableStatement(stmt))
      for (const decl of stmt.declarationList.declarations) if (ts.isIdentifier(decl.name) && decl.initializer !== undefined) exports.set(decl.name.text, decl.initializer)
  }
  const walk = async (node: Node): Promise<void> => {
    if (ts.isCallExpression(node) || ts.isNewExpression(node)) {
      const target = node.expression
      let name: string | undefined
      if (ts.isPropertyAccessExpression(target)) name = target.name.text
      else if (ts.isElementAccessExpression(target) && ts.isStringLiteralLike(target.argumentExpression)) name = target.argumentExpression.text
      else if (ts.isIdentifier(target)) {
        const symbol = await program.checker.getSymbolAtLocation(target)
        name = symbol !== undefined ? (importApi.get(symbol) ?? target.text) : target.text
        if (name === "require" && symbol === undefined && node.arguments?.[0] !== undefined && ts.isStringLiteralLike(node.arguments[0])) noteModule(node.arguments[0].text)
      }
      if (name !== undefined) for (const rule of ruleForMember(name)) candidates.push({ rule, node })
    }
    if (ts.isIdentifier(node) && node.text === "process" && (await program.checker.getSymbolAtLocation(node)) === undefined) available.add(TICK)
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(node.left)) {
      const target = node.left.expression
      if (ts.isIdentifier(target) && target.text === "module" && node.left.name.text === "exports") exports.set("default", node.right)
      else if (ts.isIdentifier(target) && target.text === "exports") exports.set(node.left.name.text, node.right)
      else if (ts.isPropertyAccessExpression(target) && ts.isIdentifier(target.expression) && target.expression.text === "module" && target.name.text === "exports")
        exports.set(node.left.name.text, node.right)
    }
    await forEachChildAsync(node, walk)
  }
  await walk(ast)
  return { available, candidates, dependencies, exports }
}

const moduleSources = (ctx: SourceBatch, program: DataflowProgram): ReadonlyMap<string, Source> => {
  const ts = ctx.ts
  return new Map(
    ctx.codeFiles.flatMap(({ path }) => {
      const ast = program.getSourceFile(path)
      if (ast === undefined) return []
      const esm = /\.m[jt]s$/.test(path) || (!/\.c[jt]s$/.test(path) && ts.isExternalModule(ast))
      return [[path, { path, ast, esm }] as const]
    })
  )
}

const workload = async (program: DataflowProgram, sources: ReadonlyMap<string, Source>, enabled: ReadonlySet<Rule>, selected?: ReadonlySet<string>): Promise<Work[]> => {
  const inventories = new Map(await mapAsync([...sources], async ([path, source]) => [path, await inventoryOf(program, source.ast)]))
  const known = new Set(sources.keys())
  const jobs: Work[] = []
  for (const [path, source] of sources) {
    const files = new Set([path])
    for (const file of files)
      for (const specifier of inventories.get(file)!.dependencies) {
        const dependency = resolveLocalTsImport(file, specifier, known)
        if (dependency !== undefined) files.add(dependency)
      }
    if (selected !== undefined && ![...files].some((file) => selected.has(file))) continue
    const available = new Set([...files].flatMap((file) => [...inventories.get(file)!.available]).filter((rule) => enabled.has(rule)))
    if (available.size === 0) continue
    const candidates = [...files].flatMap((file) =>
      selected !== undefined && !selected.has(file) ? [] : inventories.get(file)!.candidates.filter(({ rule }) => available.has(rule))
    )
    const present = new Set(candidates.map((cand) => cand.rule))
    if (selected === undefined || selected.has(path))
      for (const rule of available) {
        if (!present.has(rule)) candidates.push({ node: source.ast, rule })
      }
    jobs.push({ source, candidates })
    for (const [name, node] of inventories.get(path)!.exports) jobs.push({ source, entry: { name, node }, candidates })
  }
  return jobs
}

export interface Lowered {
  readonly rows: readonly Observation[]
  readonly issues: readonly Issue[]
  readonly bounds: { readonly choiceLimit: number; readonly turnLimit: number; readonly evaluationSteps: number }
}

const closingReason = (unknown: unknown): string =>
  unknown instanceof Opaque ? unknown.message : unknown instanceof Error ? "Node lowering could not finish: " + unknown.message : "The Node host execution did not finish."

const fault = (r: Runtime, error: RuntimeThrow, anchor: Node): void => {
  if (isRef(error.value)) r.escapedErrors.add(error.value.id)
  r.record(anchor, "uncaught entry error", { error: describe(error.value) })
}

const runWork = async (r: Runtime, sources: ReadonlyMap<string, Source>, job: Work): Promise<readonly unknown[]> => {
  const modules = new Modules(r, sources)
  const { vm } = modules
  const anchor = job.entry?.node ?? job.source.ast
  const entryArgs: unknown[] = []
  let base = 0
  let split = -1
  let limit = 0
  let completed = false
  try {
    const init = await startAsync(vm, modules.initialize(job.source))
    r.object(init).promise!.observed = true
    const initialized = await drain(vm, job.source.ast, job.source.esm, init)
    const state = r.object(init).promise!
    if (state.status === "rejected") {
      fault(r, new RuntimeThrow(state.result), anchor)
      completed = true
      return entryArgs
    }
    if (job.entry === undefined) {
      completed = initialized.complete
      return entryArgs
    }
    if (state.status !== "resolved" || !initialized.idle) {
      r.issue(anchor, "The module did not reach a completed state before its exported entry could run.")
      return entryArgs
    }
    const entry = await modules.entry(job.source, job.entry.name)
    if (!callable(entry)) {
      completed = true
      return entryArgs
    }
    base = r.listenerOps.length
    limit = r.id()
    const twice = r.enabled.has(EMITTER) || r.enabled.has(ALS)
    const overlap = twice && r.choose("request scheduling for " + job.entry.name, 2) === 1
    const launch = async (request: number): Promise<void> => {
      const before = r.request
      r.request = request
      try {
        const args = await entryInputs(vm, entry)
        const supplied = args.map((arg) => describeInput(r, arg))
        entryArgs.push({ request, args: supplied })
        r.record(anchor, "call exported entry", { name: job.entry!.name, request, args: supplied })
        const result = await runCode(vm, vm.invoke(entry, args, undefined, anchor))
        if (isRef(result)) {
          const promise = r.object(result).promise
          if (promise !== undefined) promise.observed = true
          r.resources.set("entry return:" + request, result)
        }
      } finally {
        r.request = before
      }
    }
    await launch(1)
    if (overlap) await launch(2)
    const after = await drain(vm, anchor, false)
    completed = after.complete
    if (twice && !overlap && after.idle) {
      split = r.listenerOps.length
      await launch(2)
      completed = (await drain(vm, anchor, false)).complete
    }
  } catch (error) {
    if (error instanceof RuntimeThrow) {
      fault(r, error, anchor)
      completed = true
    } else throw error
  } finally {
    if (completed) {
      finishEmitter(r, base, split, limit)
      finishPipes(r)
      finishFiles(r)
    }
  }
  return entryArgs
}

export const lowerNode = async (ctx: SourceBatch, enabled: ReadonlySet<Rule>): Promise<Lowered> => {
  const program = await getOrCreateDataflowProgram(ctx.ts, ctx.codeFiles)
  const sources = moduleSources(ctx, program)
  const rows: Observation[] = []
  const issues: Issue[] = []
  const choiceLimit = Math.max(1, Math.min(ctx.opts.maxStates ?? 128, 512))
  const turnLimit = Math.max(1, Math.min(ctx.opts.maxStates ?? 64, 96))
  const evaluationSteps = 20_000
  const selected = ctx.opts.onlyFiles
  const bounds = { choiceLimit, turnLimit, evaluationSteps }
  for (const job of await workload(program, sources, enabled, selected)) {
    if (ctx.opts.skipProve || ctx.opts.skipSmt || ctx.opts.signal?.aborted) {
      const reason = ctx.opts.signal?.aborted ? "Node host verification was cancelled." : "Node host kernel verification was disabled."
      for (const { rule, node } of job.candidates) issues.push({ rule, site: point(node.getSourceFile(), node.getStart()), reason })
      continue
    }
    const candidates = new Map(job.candidates.map((row) => [JSON.stringify([row.rule, row.node.getSourceFile().fileName, row.node.getStart()]), row]))
    const reasons = new Set<string>()
    const specific = new Map<Rule, Set<string>>()
    const deadline = Date.now() + Math.max(1, ctx.opts.timeoutMs ?? 10_000)
    const tapes: number[][] = [[]]
    const local: Observation[] = []
    for (let index = 0; index < tapes.length; index++) {
      if (index >= choiceLimit || Date.now() > deadline || ctx.opts.signal?.aborted) {
        reasons.add(ctx.opts.signal?.aborted ? "Node host verification was cancelled." : "The Node host schedule or deadline bound left an unexplored execution.")
        break
      }
      const tape = tapes[index]!
      const r = new Runtime(
        program,
        tape,
        { steps: evaluationSteps, turns: turnLimit, deadline, ...(ctx.opts.signal === undefined ? {} : { signal: ctx.opts.signal }) },
        enabled,
        selected
      )
      let entryArgs: readonly unknown[] = []
      try {
        entryArgs = await runWork(r, sources, job)
      } catch (error) {
        if (error instanceof Choice) {
          for (let value = 0; value < error.count; value++) tapes.push([...tape, value])
          continue
        }
        reasons.add(closingReason(error))
      }
      for (const note of r.notes) reasons.add(note)
      for (const [rule, notes] of r.ruleNotes) {
        const known = specific.get(rule) ?? new Set()
        for (const reason of notes) known.add(reason)
        specific.set(rule, known)
      }
      for (const row of r.observations)
        local.push({
          ...row,
          facts: { ...row.facts, workload: job.source.path, entry: job.entry?.name, entryArguments: entryArgs, choices: r.choices, bounds },
        })
    }
    for (const row of local) rows.push(row)
    if (reasons.size === 0 && specific.size === 0) continue
    const unknownSites = new Map(
      [...candidates.values()].map(({ rule, node }) => {
        const site = point(node.getSourceFile(), node.getStart())
        return [JSON.stringify([rule, site.file, site.offset]), { rule, site }]
      })
    )
    for (const row of local) unknownSites.set(JSON.stringify([row.rule, row.site.file, row.site.offset]), { rule: row.rule, site: row.site })
    for (const { rule, site } of unknownSites.values()) for (const reason of [...reasons, ...(specific.get(rule) ?? [])]) issues.push({ rule, site, reason })
  }
  return { rows, issues, bounds }
}
