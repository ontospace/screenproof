import { mapAsync } from "../../../lang/ts/async"
import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { CallExpression, FunctionLikeDeclaration, Identifier, Node, ParameterDeclaration, SourceFile, Type } from "../../../lang/ts"
import type { SourceBatch } from "../../../standard/define"
import { resolveLocalTsImport, unwrapExpr } from "../../../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../../../verify/ts-dataflow/lib-source"
import { Boundary, Branch, Decisions, location, type Site } from "../nav/model"
import { BrowserPromise, JavaScriptThrow, RecordValue, type Value } from "../nav/values"
import { ByteValue, BodyValue } from "./streams"
import { OriginPart } from "./origins"
import { FetchHost } from "./host"
import type { FetchConfiguration } from "./configuration"
import { ABORT, BODY, CORS, LOCK, ORIGIN, STATUS, TEXT, type FetchRule, type Issue, type Row } from "./model"

interface Candidate {
  readonly node: Node
  readonly rules: readonly FetchRule[]
}
interface Root {
  readonly source: SourceFile
  readonly node: FunctionLikeDeclaration
  readonly binding?: Identifier
}
interface Plan {
  readonly source: SourceFile
  readonly files: readonly SourceFile[]
  readonly roots: readonly Root[]
  readonly candidates: readonly Candidate[]
  readonly unavailable: readonly string[]
}

export interface Project {
  readonly ctx: SourceBatch
  readonly program: DataflowProgram
  readonly plans: readonly Plan[]
  readonly site: (node: Node) => Site
  readonly active: ReadonlySet<FetchRule>
}

const edges = (program: DataflowProgram, source: SourceFile): string[] => {
  const { ts } = program
  return source.statements.flatMap((node) => {
    if (!(ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) || node.moduleSpecifier === undefined || !ts.isStringLiteralLike(node.moduleSpecifier)) return []
    if (ts.isExportDeclaration(node) && node.isTypeOnly) return []
    if (ts.isImportDeclaration(node)) {
      const clause = node.importClause
      if (isTypeOnlyImport(clause)) return []
      if (
        !clause?.name &&
        clause?.namedBindings &&
        ts.isNamedImports(clause.namedBindings) &&
        clause.namedBindings.elements.length !== 0 &&
        clause.namedBindings.elements.every((element) => element.isTypeOnly)
      )
        return []
    }
    return [node.moduleSpecifier.text]
  })
}

const hints = new Map<string, FetchRule[]>()
for (const [rule, names] of [
  [BODY, ["fetch", "Request", "Response", "bodyUsed", "body", "json", "text", "arrayBuffer", "bytes", "blob", "clone"]],
  [STATUS, ["fetch", "Response", "getReader", "body", "status", "json"]],
  [CORS, ["fetch", "Request"]],
  [LOCK, ["ReadableStream", "getReader", "body"]],
  [ORIGIN, ["URL", "origin", "MessageEvent"]],
  [ABORT, ["fetch", "Request", "AbortController", "AbortSignal", "aborted", "throwIfAborted"]],
  [TEXT, ["ReadableStream", "TextDecoder", "decode"]],
] as const)
  for (const name of names) hints.set(name, [...(hints.get(name) ?? []), rule])

const globalNames = new Set(["window", "globalThis", "self"])

const collectNodes = (ts: DataflowProgram["ts"], root: Node, pick: (node: Node) => boolean): Node[] => {
  const out: Node[] = []
  const walk = (node: Node): void => {
    if (pick(node)) out.push(node)
    ts.forEachChild(node, walk)
  }
  walk(root)
  return out
}

const candidates = async (program: DataflowProgram, source: SourceFile, active: ReadonlySet<FetchRule>): Promise<Candidate[]> => {
  const { ts } = program
  const matched = collectNodes(ts, source, (n) => (ts.isIdentifier(n) || ts.isStringLiteralLike(n)) && (globalNames.has(n.text) || hints.has(n.text)))
  const out: Candidate[] = []
  for (const node of matched) {
    const name = (node as Identifier).text
    if (globalNames.has(name) && ts.isIdentifier(node)) {
      const decl = (await program.symbolOf(node))?.declarations?.[0]
      if (decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH) {
        out.push({ node, rules: [...active] })
        continue
      }
    }
    const selected = (hints.get(name) ?? []).filter((rule) => active.has(rule))
    if (selected.length !== 0) out.push({ node, rules: selected })
  }
  return out
}

const functionEntry = (program: DataflowProgram, node: Node): node is FunctionLikeDeclaration =>
  program.ts.isArrowFunction(node) || program.ts.isFunctionDeclaration(node) || program.ts.isFunctionExpression(node)

const roots = async (program: DataflowProgram, source: SourceFile, called: ReadonlySet<Node>): Promise<Root[]> => {
  const { checker, ts } = program
  const symbol = await checker.getSymbolAtLocation(source)
  const result = new Map<Node, Root>()
  const add = (declaration: Node, exported: boolean): void => {
    const fn = ts.isVariableDeclaration(declaration) ? declaration.initializer : ts.isExportAssignment(declaration) ? declaration.expression : declaration
    if (fn === undefined) return
    const possible = ts.isExpression(fn) ? unwrapExpr(ts, fn) : fn
    if (!functionEntry(program, possible) || possible.body === undefined || (called.has(possible) && !exported)) return
    const name = ts.isVariableDeclaration(declaration) || ts.isFunctionDeclaration(declaration) ? declaration.name : undefined
    if (possible.getSourceFile() === source) result.set(possible, { source, node: possible, binding: name !== undefined && ts.isIdentifier(name) ? name : undefined })
  }
  if (symbol !== undefined) {
    for (const exported of await checker.getExportsOfModule(symbol)) {
      const actual = (exported.flags & ts.SymbolFlags.Alias) === 0 ? exported : await checker.getAliasedSymbol(exported)
      const declaration = actual.valueDeclaration ?? actual.declarations?.[0]
      if (
        declaration !== undefined &&
        !called.has(declaration) &&
        !(ts.isVariableDeclaration(declaration) && declaration.initializer !== undefined && called.has(declaration.initializer))
      )
        add(declaration, true)
    }
  }
  for (const node of source.statements) {
    if (ts.isFunctionDeclaration(node)) add(node, false)
    if (ts.isVariableStatement(node)) for (const declaration of node.declarationList.declarations) add(declaration, false)
    if (ts.isExportAssignment(node)) add(node, true)
  }
  return [...result.values()]
}

export const lowerProject = async (ctx: SourceBatch, active: ReadonlySet<FetchRule>): Promise<Project> => {
  const program = await getOrCreateDataflowProgram(ctx.ts, ctx.codeFiles)
  const { ts } = program
  const paths = new Set(ctx.codeFiles.map(({ path }) => path))
  const sourcePaths = new Map(
    ctx.codeFiles.flatMap(({ path }) => {
      const source = program.getSourceFile(path)
      return source === undefined ? [] : [[source, path] as const]
    })
  )
  const site = (node: Node): Site => {
    const file = node.getSourceFile()
    const offset = node.getStart(file)
    const position = file.getLineAndCharacterOfPosition(offset)
    return { file: sourcePaths.get(file) ?? file.fileName, line: position.line + 1, column: position.character + 1, offset }
  }
  const found = new Map(await mapAsync([...sourcePaths.keys()], async (source) => [source, await candidates(program, source, active)]))
  const called = new Set<Node>()
  const callsScanned = new Set<SourceFile>()
  const importers = new Map<string, Set<string>>()
  const imported = new Set<string>()
  for (const [source, path] of sourcePaths)
    for (const dependency of edges(program, source)) {
      const target = resolveLocalTsImport(path, dependency, paths)
      if (target === undefined) continue
      imported.add(target)
      const list = importers.get(target) ?? new Set<string>()
      list.add(path)
      importers.set(target, list)
    }
  const scanCallsFor = async (entry: string): Promise<void> => {
    const entrySf = program.getSourceFile(entry)
    if (entrySf === undefined) return
    const queue = [entry],
      seen = new Set<string>(),
      isMod = ts.isExternalModule(entrySf)
    while (queue.length > 0) {
      const cur = queue.pop()!
      if (seen.has(cur)) continue
      seen.add(cur)
      const sf = program.getSourceFile(cur)
      if (sf !== undefined && !callsScanned.has(sf)) {
        callsScanned.add(sf)
        for (const c of collectNodes(ts, sf, ts.isCallExpression)) {
          const t = await program.resolveCalleeDecl(c as CallExpression)
          if (t?.body !== undefined) called.add(t)
        }
      }
      if (!isMod) for (const caller of importers.get(cur) ?? []) queue.push(caller)
    }
  }
  const plans: Plan[] = []
  for (const [source, path] of sourcePaths) {
    const files: SourceFile[] = []
    const unavailable = new Set<string>()
    const seen = new Set<string>()
    const visiting = new Set<string>()
    const visit = (current: SourceFile, relative: string): void => {
      if (visiting.has(relative)) {
        unavailable.add(`Cyclic runtime module initialization involves '${relative}'.`)
        return
      }
      if (seen.has(relative)) return
      seen.add(relative)
      visiting.add(relative)
      for (const dependency of edges(program, current)) {
        const target = resolveLocalTsImport(relative, dependency, paths)
        const local = target === undefined ? undefined : program.getSourceFile(target)
        if (local !== undefined && target !== undefined) visit(local, target)
        else unavailable.add(`Runtime module '${dependency}' is outside the local Fetch projection.`)
      }
      visiting.delete(relative)
      files.push(current)
    }
    visit(source, path)
    const candidatesInPlan = files.flatMap((file) => found.get(file) ?? []).filter(({ node }) => ctx.opts.onlyFiles === undefined || ctx.opts.onlyFiles.has(site(node).file))
    if (candidatesInPlan.length === 0) continue
    await scanCallsFor(path)
    const entries = await roots(program, source, called)
    if (imported.has(path) && entries.length === 0) continue
    plans.push({ source, files, roots: entries, candidates: candidatesInPlan, unavailable: [...unavailable] })
  }
  return { ctx, program, plans, site, active }
}

interface Inputs {
  readonly recorded: Map<string, unknown>
  sampled: boolean
}

const ambientType = async (host: FetchHost, site: Node): Promise<string | undefined> => {
  const ts = host.program.ts
  if (!ts.isTypeReferenceNode(site) || !ts.isIdentifier(site.typeName)) return undefined
  const symbol = await host.program.symbolOf(site.typeName)
  const declaration = symbol?.declarations?.[0]
  const checkerSymbol = await host.program.checker.getSymbolAtLocation(site.typeName)
  if (declaration === undefined && checkerSymbol !== undefined) return undefined
  if (declaration !== undefined && declaration.getSourceFile().fileName !== SYNTHETIC_LIB_PATH) return undefined
  return site.typeName.text
}

const parameter = async (host: FetchHost, type: Type, name: string, at: Node, inputs: Inputs, depth = 0): Promise<Value> => {
  const { ts, checker } = host.program
  if (depth > 4) throw new Boundary("This function argument type exceeds the finite property depth.", at)
  const flag = type.flags
  if (type.isStringLiteral() || type.isNumberLiteral()) {
    inputs.recorded.set(name, type.value)
    return type.value
  }
  if ((flag & ts.TypeFlags.BooleanLiteral) !== 0) {
    const value = (await checker.typeToString(type)) === "true"
    inputs.recorded.set(name, value)
    return value
  }
  if (type.isUnion()) {
    const choices = type.types.filter((value) => (value.flags & ts.TypeFlags.Never) === 0)
    if (choices.length === 0 || choices.length > 16) throw new Boundary("This function argument needs a finite union of at most 16 members.", at)
    return await parameter(host, choices[host.decisions.select(choices.length, `argument union ${name}`)]!, name, at, inputs, depth)
  }
  if ((flag & ts.TypeFlags.Boolean) !== 0) {
    const value = host.decisions.select(2, `boolean argument ${name}`) === 0
    inputs.recorded.set(name, value)
    return value
  }
  if ((flag & ts.TypeFlags.Null) !== 0) return null
  if ((flag & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) !== 0) return undefined
  if ((flag & (ts.TypeFlags.String | ts.TypeFlags.Number)) !== 0) {
    inputs.sampled = true
    const words = ["", "ok", "null", "data:text/plain,apple", "data:text/plain,berry", host.config.base.href, "https://different.invalid/data"]
    const numbers = [0, 1, 2, 3, 5, 10, 100, 1000]
    const samples = (flag & ts.TypeFlags.String) !== 0 ? words : numbers
    const value = samples[host.decisions.select(samples.length, `sample argument ${name}`)]!
    inputs.recorded.set(name, value)
    return value
  }
  if (ts.isParameter(at) && at.type !== undefined) {
    const role = await ambientType(host, at.type)
    const native = await nativeInput(host, role, name, at, inputs)
    if (native !== undefined) return native
  }
  if (await checker.isTupleType(type)) {
    return await mapAsync(await checker.getTypeArguments(type), async (member, index) => await parameter(host, member, name + "." + index, at, inputs, depth + 1))
  }
  if (
    (flag & ts.TypeFlags.Object) !== 0 &&
    (await type.getCallSignatures()).length === 0 &&
    !(await checker.isArrayType(type)) &&
    (await checker.getIndexInfosOfType(type)).length === 0
  ) {
    const fields = await checker.getPropertiesOfType(type)
    if (fields.length > 12) throw new Boundary("This input record exceeds twelve fields.", at)
    const record = new RecordValue()
    for (const field of fields) {
      const decl = field.valueDeclaration ?? field.declarations?.[0]
      if (decl === undefined) throw new Boundary("An input property declaration is unresolved.", at)
      if ((field.flags & ts.SymbolFlags.Optional) !== 0 && host.decisions.select(2, `optional field ${name}.${field.name}`) === 0) continue
      record.fields.set(field.name, await parameter(host, await checker.getTypeOfSymbolAtLocation(field, decl), name + "." + field.name, decl, inputs, depth + 1))
    }
    return record
  }
  throw new Boundary(`Entry argument '${name}' has no supported runtime domain.`, at)
}

const nativeInput = async (host: FetchHost, role: string | undefined, name: string, site: Node, inputs: Inputs): Promise<Value> => {
  if (role === "AbortSignal") {
    const mode = host.decisions.select(4, `input AbortSignal state and schedule ${name}`)
    const signal = mode < 2 ? host.abort.signal() : host.abort.timeout(mode === 2 ? 0 : 8, site)
    if (mode === 1) await host.abort.abort(signal, undefined, site)
    signal.outlives = true
    inputs.recorded.set(name, { native: role, aborted: mode === 1, deadline: mode === 2 ? 0 : mode === 3 ? 8 : null })
    return signal
  }
  if (role === "Response" || role === "ReadableStream" || role === "Uint8Array") {
    const mode = host.decisions.select(4, `input ${role} byte chunks`)
    const chunks = mode === 0 ? [[0xe2], [0x82, 0xac]] : mode === 1 ? [[0x61], [0x62]] : mode === 2 ? [[0xe2, 0x82, 0xac]] : []
    const projected = chunks.map((part) => new ByteValue(new Uint8Array(part)))
    inputs.recorded.set(name, { native: role, chunks })
    if (role === "Uint8Array") return new ByteValue(new Uint8Array(chunks.flat()))
    if (role === "ReadableStream") return await host.streams.makeClosed(projected)
    const status = mode === 3 ? 204 : 200
    return new BodyValue(host.id(), "Response", mode === 3 ? null : await host.streams.makeClosed(projected), status, "Basic", "", undefined, false)
  }
  if (role === "URL" || role === "MessageEvent") {
    const mode = host.decisions.select(3, `input ${role} origin`)
    const href = mode === 0 ? host.config.base.href : mode === 1 ? "data:text/plain,source" : "blob:https://other.invalid/example"
    inputs.recorded.set(name, { native: role, href })
    const target = host.origins.url(href, undefined, site)
    if (role === "URL") return target
    const event = new RecordValue()
    event.fields.set("origin", new OriginPart(target, host.origins.info(target)))
    event.fields.set("data", undefined)
    return event
  }
  return undefined
}

const argument = async (host: FetchHost, item: ParameterDeclaration, inputs: Inputs): Promise<Value> => {
  const name = item.name.getText()
  if (item.dotDotDotToken) throw new Boundary("The entry has an unbounded rest parameter.", item)
  if (item.initializer !== undefined && host.decisions.select(2, `default value ${name}`) === 0) return undefined
  return await parameter(host, await host.program.checker.getTypeAtLocation(item.name), name, item, inputs)
}

const surface = async (host: FetchHost, file: SourceFile): Promise<void> => {
  const { checker, ts } = host.program
  const module = await checker.getSymbolAtLocation(file)
  if (module === undefined) return
  for (const binding of await checker.getExportsOfModule(module)) {
    const resolved = (binding.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(binding) : binding
    const declaration = resolved.valueDeclaration ?? resolved.declarations?.[0]
    if (declaration === undefined || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name)) continue
    const id = await host.program.symbolId(declaration.name)
    const frame = host.vm.frame(declaration.getSourceFile())
    if (id === undefined) continue
    host.publicCells.add(id)
    if (frame.scope.has(id)) host.expose(frame.scope.get(id), true)
  }
}

const forScope = async (project: Project, plan: Plan, root: Root | undefined): Promise<readonly Candidate[]> => {
  const { ts } = project.program
  if (root === undefined)
    return plan.candidates.filter(({ node }) => {
      for (let cur = node.parent; cur !== undefined; cur = cur.parent)
        if (ts.isFunctionLike(cur)) return ts.isArrowFunction(cur) || ts.isFunctionExpression(cur) || ts.isMethodDeclaration(cur)
      return true
    })
  const direct = new Set<Node>()
  const visited = new Set<Node>()
  const trace = async (node: Node): Promise<void> => {
    const pending = collectNodes(ts, node, (cur) => {
      if (visited.has(cur)) return false
      visited.add(cur)
      direct.add(cur)
      return ts.isCallExpression(cur) || ts.isIdentifier(cur)
    })
    for (const cur of pending) {
      if (ts.isCallExpression(cur)) {
        const fn = await project.program.resolveCalleeDecl(cur)
        if (fn?.body !== undefined) await trace(fn)
      } else {
        const binding = (await project.program.symbolOf(cur))?.valueDeclaration
        if (binding !== undefined && ts.isVariableDeclaration(binding) && binding.initializer !== undefined) await trace(binding.initializer)
      }
    }
  }
  await trace(root.node)
  const result = plan.candidates.filter((item) => direct.has(item.node))
  if (result.length !== 0) return result
  return []
}

export const candidateIssues = (project: Project, reason: string): Issue[] =>
  project.plans.flatMap((plan) => plan.candidates.flatMap(({ node, rules }) => rules.map((rule) => ({ rule, site: project.site(node), reason }))))

export const explore = async (project: Project, config: FetchConfiguration): Promise<{ rows: Row[]; issues: Issue[] }> => {
  const { opts } = project.ctx
  const rows: Row[] = []
  const issues: Issue[] = []
  const pathCap = Math.max(1, Math.min(224, opts.maxStates ?? 224))
  const fuel = Math.max(64, Math.min(20000, (opts.maxStates ?? 512) * 32))
  for (const plan of project.plans) {
    const limited = plan.roots.slice(0, 24)
    if (plan.roots.length > limited.length)
      issues.push(
        ...plan.candidates.flatMap(({ node, rules }) => rules.map((rule) => ({ rule, site: project.site(node), reason: "The module has more than 24 candidate entry functions." })))
      )
    for (const root of [undefined, ...limited]) {
      const scoped = await forScope(project, plan, root)
      const scopeIssues = (reason: string): void => {
        for (const candidate of scoped) for (const rule of candidate.rules) issues.push({ rule, site: project.site(candidate.node), reason })
      }
      if (scoped.length === 0) continue
      const entry = root === undefined ? project.site(plan.source).file : location(project.site(root.node))
      const work: number[][] = [[]]
      let seen = 0
      const reached: Row[] = []
      let incomplete = false
      const block = (reason: string): void => {
        incomplete = true
        scopeIssues(reason)
      }
      for (const failure of plan.unavailable) block(failure)
      while (work.length !== 0 && seen < pathCap && plan.unavailable.length === 0) {
        if (opts.signal?.aborted) {
          block("The Fetch exploration was cancelled.")
          break
        }
        const decisions = new Decisions(work.pop()!)
        const host = new FetchHost(project.program, config, decisions, project.site, project.active, opts.signal, fuel)
        const inputs: Inputs = { recorded: new Map(), sampled: false }
        seen += 1
        try {
          await run(host, plan, root, entry, inputs)
          if (inputs.sampled) block("Some primitive entry arguments have an open domain. Concrete failures replay, but sampled inputs cannot establish a universal claim.")
        } catch (error) {
          if (error instanceof Branch) {
            for (let index = error.count - 1; index >= 0; index -= 1) work.push([...decisions.path, index])
            continue
          }
          if (!(error instanceof Boundary)) throw error
          block(error.message)
        }
        issues.push(...host.issues)
        const input = {
          entry,
          args: Object.fromEntries(inputs.recorded),
          choices: [...decisions.trace],
          jobs: [...host.schedule.trace],
          origins: { base: config.base.href, opaque: config.sandboxed },
        }
        for (const { node, ...row } of host.rows) {
          const site = project.site(node)
          if (opts.onlyFiles === undefined || opts.onlyFiles.has(site.file)) reached.push({ ...row, site, input })
        }
      }
      if (work.length !== 0 && !opts.signal?.aborted && plan.unavailable.length === 0) block(`The Fetch decision frontier exceeded ${pathCap} states.`)
      if (incomplete) for (const row of reached) issues.push({ rule: row.rule, site: row.site, reason: "An execution lane at this obligation remains unresolved." })
      rows.push(...reached)
    }
  }
  return { rows, issues: opts.onlyFiles === undefined ? issues : issues.filter((item) => opts.onlyFiles?.has(item.site.file)) }
}

const run = async (host: FetchHost, plan: Plan, root: Root | undefined, entry: string, inputs: Inputs): Promise<void> => {
  let result: Value
  let thrown = false
  await host.schedule.within({ effect: entry }, async () => {
    for (const file of plan.files) await surface(host, file)
    for (const file of plan.files) {
      const loaded = await host.vm.module(file)
      if (loaded.state === "pending") await host.schedule.drain()
      if (loaded.state === "pending") throw new Boundary("A module waits on an unmodeled completion.", file)
      if (loaded.state === "rejected") {
        thrown = true
        break
      }
    }
    if (root === undefined || thrown) return
    const args = await mapAsync(root.node.parameters, async (item) => await argument(host, item, inputs))
    for (const value of args) host.expose(value, true)
    const callable = root.binding === undefined ? host.vm.callable(root.node) : await host.vm.lookup(root.binding, host.vm.frame(root.source))
    try {
      result = await host.vm.invoke(callable, args, root.node)
    } catch (error) {
      if (!(error instanceof JavaScriptThrow)) throw error
      thrown = true
    }
  })
  if (result instanceof BrowserPromise) {
    const pending = result
    host.schedule.wait(pending, "operation completion", async () => await host.finishLifecycle(pending.state === "fulfilled" ? pending.value : undefined))
    await host.schedule.drain()
    if (pending.state === "pending") throw new Boundary("An operation waits on a stream or promise that never settles in this schedule.", root?.node)
  } else {
    await host.finishLifecycle(thrown ? undefined : result)
    await host.schedule.drain()
  }
  host.finishBehavior()
}
