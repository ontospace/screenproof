import { flatMapAsync } from "../../../lang/ts/async"
import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { FunctionLikeDeclaration, Node, ParameterDeclaration, SourceFile, Statement, Type } from "../../../lang/ts"
import { isStylePath } from "../../../extract/css/paths"
import { resolveLocalTsImport } from "../../../verify/ast-utils"
import { invokeIntrinsic } from "./builtins"
import { actualArgs, block, statements, unknownEntry } from "./control"
import { evaluate, readIdentifier } from "./expressions"
import { advanceTurn } from "./lifecycle"
import { awaitProjected } from "./scheduler"
import {
  bool,
  fork,
  isKind,
  JSON_RULE,
  LIFECYCLE,
  Model,
  NAN,
  newState,
  noProperties,
  num,
  REGEXP,
  SORT,
  step,
  TEXT,
  unknown,
  widen,
  type Engine,
  type Fn,
  type Frame,
  type Rule,
  type State,
  type Steps,
  type Value,
} from "./model"
import { inputTerm } from "./numeric"
import { exploreReentry } from "./reentry"
import { observeNumber } from "./obligations"

const isAsync = (m: Model, declaration: FunctionLikeDeclaration): boolean => declaration.modifiers?.some((marker) => marker.kind === m.ts.SyntaxKind.AsyncKeyword) ?? false

const canSuspend = (m: Model, body: Node): boolean => {
  const ts = m.ts
  let found = false
  const walk = (node: Node): void => {
    if (found || (node !== body && ts.isFunctionLike(node))) return
    if (ts.isAwaitExpression(node) || (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.AwaitUsing) === ts.NodeFlags.AwaitUsing)) {
      found = true
      return
    }
    ts.forEachChild(node, walk)
  }
  walk(body)
  return found
}

const callFunction = async (e: Engine, callee: Fn, args: readonly Value[], receiver: Value, s: State, caller: Frame, site: Node): Promise<Steps> => {
  const { model } = e
  const d = callee.node
  if (d.body === undefined || d.asteriskToken !== undefined)
    return step(widen(s, "The local callable's body or generator execution is unavailable."), unknown("Missing ordinary function execution."))
  if (caller.depth >= 12) return step(widen(s, "The local call stack exceeded 12 frames."), unknown("Call-depth bound exceeded."))
  let bodyThis = receiver
  if (callee.arrow) bodyThis = callee.env.thisValue
  const frame = { env: model.env(d, callee.env, bodyThis), depth: caller.depth + 1, anchor: d, ...(caller.pure === undefined ? {} : { pure: caller.pure }) }
  const asynchronous = isAsync(model, d)
  const body = d.body
  if (asynchronous && !caller.awaited && canSuspend(model, body)) {
    const promise = model.alloc(s, { kind: "promise", properties: noProperties, pending: true })
    return step(widen(s, "A detached async call can interleave with the current job after suspension."), promise)
  }
  return await flatMapAsync(await actualArgs(e, d.parameters, args, { state: s, value: frame }), async ({ state, value: target }) => {
    const output = model.ts.isBlock(body)
      ? await block(e, body, state, target)
      : (await e.eval(body, state, target)).map(({ state: after, value: v }) => ({
          state: after,
          value: { kind: isKind(v, "exception") ? ("throw" as const) : ("return" as const), value: isKind(v, "exception") ? v.value : v, origin: body },
        }))
    return output.map(({ state: after, value: completion }) => {
      const value = completion.kind === "throw" ? ({ kind: "exception", value: completion.value } as const) : completion.kind === "return" ? completion.value : undefined
      if (!caller.pure && completion.kind === "return") observeNumber(model, after, completion.origin ?? site, value)
      if (!asynchronous) return { state: after, value }
      const promise = model.alloc(after, { kind: "promise", properties: noProperties, promise: value })
      return { state: after, value: promise }
    })
  })
}

export const engineFor = (model: Model): Engine => {
  const engine: Engine = {
    model,
    eval: async (node, state, frame) => await evaluate(engine, node, state, frame),
    turn: advanceTurn,
    awaitValue: async (value, state, frame) => await awaitProjected(engine, value, state, frame),
    invoke: async (callee, args, receiver, state, frame, site) => {
      model.tick()
      if (isKind(callee, "function")) return await callFunction(engine, callee, args, receiver, state, frame, site)
      if (isKind(callee, "intrinsic")) return await invokeIntrinsic(engine, callee, args, receiver, state, frame, site)
      if (isKind(callee, "exception")) return step(state, callee)
      if (isKind(callee, "unknown")) {
        if (!frame.pure) for (const arg of args) observeNumber(model, state, site, arg)
        return step(widen(state, callee.reason), unknown(callee.reason))
      }
      return step(state, { kind: "exception", value: "TypeError: call target is not a function" })
    },
  }
  return engine
}

interface Candidate {
  readonly node: Node
  readonly rule: Rule
}
const candidates = (m: Model, root: Node): Candidate[] => {
  const { ts } = m
  const k = ts.SyntaxKind
  const out: Candidate[] = []
  const add = (node: Node, ...rules: Rule[]): void => {
    for (const rule of rules) if (m.enabled.has(rule)) out.push({ rule, node })
  }
  const walk = (node: Node): void => {
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const property = ts.isPropertyAccessExpression(node) ? node.name.text : ts.isStringLiteralLike(node.argumentExpression) ? node.argumentExpression.text : undefined
      if (property === "sort" || property === "toSorted") add(node, SORT)
      else if (property === "stringify") add(node, JSON_RULE)
      else if (property === "parse") add(node, LIFECYCLE)
      else if (property === "parseInt" || property === "parseFloat") add(node, NAN)
      else if (property === "deref" || property === "asyncDispose" || property === "dispose") add(node, LIFECYCLE)
      else if (property === "substring" || property === "slice") add(node, TEXT)
      else if (property === "test" || property === "exec") add(node, REGEXP, TEXT)
    }
    if (ts.isVariableDeclarationList(node) && (node.flags & ts.NodeFlags.Using) !== 0) add(node, LIFECYCLE)
    if (ts.isNewExpression(node) && ts.isIdentifier(node.expression) && (node.expression.text === "Date" || node.expression.text === "WeakRef")) add(node, LIFECYCLE)
    if (ts.isNumericLiteral(node) && !Number.isSafeInteger(Number(node.text))) add(node, NAN)
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && ["Number", "parseInt", "parseFloat"].includes(node.expression.text)) add(node, NAN)
    if (ts.isBinaryExpression(node) && [k.PlusToken, k.MinusToken, k.AsteriskToken, k.SlashToken, k.PercentToken].includes(node.operatorToken.kind)) add(node, NAN)
    if (
      ts.isBinaryExpression(node) &&
      (node.operatorToken.kind === k.LessThanToken ||
        node.operatorToken.kind === k.LessThanEqualsToken ||
        node.operatorToken.kind === k.GreaterThanToken ||
        node.operatorToken.kind === k.GreaterThanEqualsToken)
    )
      add(node, NAN)
    ts.forEachChild(node, walk)
  }
  walk(root)
  return out
}

const runtimeImports = (m: Model, source: SourceFile): string[] => {
  const { ts } = m
  return source.statements.flatMap((line) => {
    if (!ts.isImportDeclaration(line) && !ts.isExportDeclaration(line)) return []
    if (ts.isImportDeclaration(line) && isTypeOnlyImport(line.importClause)) return []
    if (ts.isExportDeclaration(line) && line.isTypeOnly) return []
    const specifier = line.moduleSpecifier
    return specifier !== undefined && ts.isStringLiteralLike(specifier) ? [specifier.text] : []
  })
}
const dependencies = (m: Model, source: SourceFile): readonly SourceFile[] => {
  const path = m.rootFiles.get(source)
  if (path === undefined) return []
  const all = new Set(m.rootFiles.values())
  return runtimeImports(m, source).flatMap((specifier) => {
    const local = resolveLocalTsImport(path, specifier, all)
    const file = local === undefined ? undefined : m.program.getSourceFile(local)
    return file === undefined ? [] : [file]
  })
}

const initialize = async (e: Engine, source: SourceFile, state: State, stack: ReadonlySet<SourceFile> = new Set()): Promise<Steps<undefined>> => {
  const { model } = e
  if (state.moduleFailed || state.initialized.has(source)) return step(state, undefined)
  if (stack.has(source)) return step(widen(state, "A cyclic module initialization needs a live-binding evaluation order."), undefined)
  const env = model.modules.get(source)
  if (env === undefined) return step(widen(state, "This module's source is unavailable."), undefined)
  const path = model.rootFiles.get(source)!
  const all = new Set(model.rootFiles.values())
  const missing = runtimeImports(model, source).find(
    (specifier) => (specifier.startsWith("./") || specifier.startsWith("../")) && !isStylePath(specifier) && resolveLocalTsImport(path, specifier, all) === undefined
  )
  let lanes: Steps<undefined> = step(missing === undefined ? state : widen(state, `Local module '${missing}' is unavailable for runtime initialization.`), undefined)
  for (const dependency of dependencies(model, source)) lanes = await flatMapAsync(lanes, async ({ state: s }) => await initialize(e, dependency, s, new Set([...stack, source])))
  return await flatMapAsync(lanes, async ({ state: s }) =>
    s.moduleFailed
      ? step(s, undefined)
      : (await statements(e, source.statements, s, { env, anchor: source, depth: 0 }, source)).map(({ state: after, value }) => {
          after.initialized.add(source)
          return { state: value.kind === "throw" ? { ...after, moduleFailed: true } : after, value: undefined }
        })
  )
}

interface Entry {
  readonly callee: Fn
  readonly source: Node
  readonly sites: readonly Candidate[]
}
const nodeFromStatement = async (m: Model, stmt: Statement, s: State, frame: Frame): Promise<Entry[]> => {
  const { ts } = m
  if (ts.isFunctionDeclaration(stmt) && stmt.body !== undefined) {
    const fn: Value = stmt.name === undefined ? { kind: "function", node: stmt, env: frame.env, arrow: false } : await readIdentifier(m, stmt.name, s, frame)
    return isKind(fn, "function") ? [{ callee: fn, source: stmt, sites: candidates(m, stmt.body) }] : []
  }
  if (ts.isExportAssignment(stmt) && (ts.isArrowFunction(stmt.expression) || ts.isFunctionExpression(stmt.expression))) {
    const expression = stmt.expression
    return [{ callee: { kind: "function", node: expression, env: frame.env, arrow: ts.isArrowFunction(expression) }, source: stmt, sites: candidates(m, expression.body) }]
  }
  if (!ts.isVariableStatement(stmt)) return []
  return await flatMapAsync(stmt.declarationList.declarations, async (declaration) => {
    if (!ts.isIdentifier(declaration.name)) return []
    const fn = await readIdentifier(m, declaration.name, s, frame)
    if (!isKind(fn, "function") || fn.node.body === undefined) return []
    return [{ callee: fn, source: declaration, sites: candidates(m, fn.node.body) }]
  })
}

const valueForType = async (m: Model, type: Type, name: string): Promise<readonly Value[]> => {
  const { checker, ts } = m.program
  const flags = ts.TypeFlags
  if (type.isUnion()) return await flatMapAsync(type.types, async (member) => await valueForType(m, member, name))
  if (type.isNumberLiteral()) return [num(type.value)]
  if (type.isStringLiteral()) return [type.value]
  if ((type.flags & flags.BigIntLike) !== 0) return [{ kind: "integer", term: inputTerm<bigint>({ id: `i${m.id()}`, name, sort: "integer" }) }]
  if ((type.flags & flags.NumberLike) !== 0) return [num(inputTerm<number>({ id: `f${m.id()}`, name, sort: "number" }))]
  if ((type.flags & flags.StringLike) !== 0) return [{ kind: "text", id: `u${m.id()}`, name }]
  if ((type.flags & flags.BooleanLiteral) !== 0) return [bool((await checker.typeToString(type)) === "true")]
  if ((type.flags & flags.BooleanLike) !== 0) return [bool(inputTerm<boolean>({ id: `b${m.id()}`, name, sort: "bool" }))]
  if ((type.flags & flags.Null) !== 0) return [null]
  if ((type.flags & (flags.Undefined | flags.Void)) !== 0) return [undefined]
  if ((await checker.isArrayType(type)) || (await checker.isTupleType(type))) {
    const elem = await checker.getIndexTypeOfType(type, ts.IndexKind.Number)
    if (elem !== undefined && (elem.flags & flags.NumberLike) !== 0) return [{ kind: "number-array", name }]
  }
  return [unknownEntry(name)]
}

const paramDomain = async (m: Model, p: ParameterDeclaration): Promise<readonly Value[]> => {
  const name = p.name.getText()
  const ts = m.ts
  if (ts.isIdentifier(p.name) && name === "this") return [undefined]
  const type = await m.program.checker.getTypeAtLocation(p.name)
  const typed = await valueForType(m, type, name)
  if (p.initializer !== undefined || p.questionToken !== undefined) return [undefined, ...typed]
  return typed
}

const entryArgs = async (m: Model, e: Entry): Promise<readonly (readonly Value[])[]> => {
  let combinations: (readonly Value[])[] = [[]]
  for (const parameter of e.callee.node.parameters) {
    const domain = await paramDomain(m, parameter)
    if (combinations.length * domain.length > 100) throw new Error("The entry argument domains exceed 100 combinations.")
    combinations = combinations.flatMap((prefix) => domain.map((value) => [...prefix, value]))
  }
  return combinations
}

const markIncomplete = (model: Model, sites: readonly Candidate[], reason: string): void => {
  for (const { node, rule } of sites) model.issue(rule, node, reason)
}
const normalizeEntryResult = (s: State, value: Value): Value => (isKind(value, "ref") && s.heap.get(value.id)?.kind === "promise" ? s.heap.get(value.id)?.promise : value)

const exploreEntry = async (engine: Engine, entry: Entry, initial: State, caller: Frame): Promise<Steps> => {
  const { model } = engine
  try {
    return await flatMapAsync(await entryArgs(model, entry), async (args) => {
      const s = fork(initial)
      s.trace.push(`call ${entry.source.getSourceFile().fileName}:${model.location(entry.source).line}`)
      return (await engine.invoke(entry.callee, args, undefined, s, { ...caller, awaited: true }, entry.source)).map(({ state, value }) => {
        if (state.opaque !== undefined) markIncomplete(model, entry.sites, state.opaque)
        return { state, value: normalizeEntryResult(state, value) }
      })
    })
  } catch (error) {
    markIncomplete(model, entry.sites, error instanceof Error ? error.message : "The entry lowering did not complete.")
    return []
  }
}

const reachableCandidateFiles = (m: Model, source: SourceFile, entries: ReadonlyMap<SourceFile, readonly Candidate[]>): Candidate[] => {
  const found: Candidate[] = [],
    seen = new Set<SourceFile>([source])
  for (const file of seen) {
    found.push(...(entries.get(file) ?? []))
    for (const child of dependencies(m, file)) seen.add(child)
  }
  return found
}

export const exploreSources = async (model: Model): Promise<void> => {
  const engine = engineFor(model)
  const catalog = new Map([...model.rootFiles].map(([source]) => [source, candidates(model, source)]))
  for (const [source, local] of catalog) {
    const projected = reachableCandidateFiles(model, source, catalog).filter((c) => model.selected === undefined || model.selected.has(model.location(c.node).file))
    if (projected.length === 0) continue
    if (model.ctx.opts.signal?.aborted) {
      const seen = new Set<string>()
      for (const item of projected) {
        const key = `${item.rule}:${model.location(item.node).file}`
        if (seen.has(key)) continue
        seen.add(key)
        model.issue(item.rule, item.node, "JavaScript runtime verification was cancelled.")
      }
      continue
    }
    const env = model.modules.get(source)!
    const caller: Frame = { env, anchor: source, depth: 0 }
    model.resetSteps()
    try {
      for (const { state } of await initialize(engine, source, newState())) {
        if (state.opaque !== undefined) markIncomplete(model, local, state.opaque)
        if (state.moduleFailed) continue
        const entries = await flatMapAsync(source.statements, async (stmt) => await nodeFromStatement(model, stmt, state, caller))
        const results: State[] = []
        const reportRepeat = (sites: readonly Candidate[], reason: string): void =>
          markIncomplete(
            model,
            sites.filter((candidate) => candidate.rule === REGEXP),
            reason
          )
        for (const entry of entries) {
          model.resetSteps()
          const outputs = await exploreEntry(engine, entry, state, caller)
          results.push(...outputs.map((result) => result.state))
          for (const result of outputs) {
            if (isKind(result.value, "function") && result.value.node.body !== undefined) {
              const closure: Entry = { callee: result.value, source: result.value.node, sites: candidates(model, result.value.node.body) }
              const first = await exploreEntry(engine, closure, result.state, caller)
              if (model.enabled.has(REGEXP) && closure.sites.some((site) => site.rule === REGEXP))
                await exploreReentry(
                  engine,
                  {
                    environments: [closure.callee.env],
                    call: async (before) => (await exploreEntry(engine, closure, before, caller)).map((outcome) => outcome.state),
                    incomplete: (reason) => reportRepeat(closure.sites, reason),
                  },
                  caller,
                  [result.state, ...first.map((outcome) => outcome.state)]
                )
            }
          }
        }
        if (model.enabled.has(REGEXP) && projected.some((site) => site.rule === REGEXP))
          await exploreReentry(
            engine,
            {
              environments: entries.map((entry) => entry.callee.env),
              call: async (before) => await flatMapAsync(entries, async (entry) => (await exploreEntry(engine, entry, before, caller)).map((outcome) => outcome.state)),
              incomplete: (reason) => reportRepeat(projected, reason),
            },
            caller,
            [state, ...results]
          )
      }
    } catch (error) {
      markIncomplete(model, projected, error instanceof Error ? error.message : "Source initialization did not complete.")
    }
  }
}
