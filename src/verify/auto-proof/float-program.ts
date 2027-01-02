import { flatMapAsync, mapAsync, someAsync } from "../../lang/ts/async"
import { entryPlan } from "./float-entries"
import { moduleWrites } from "./float-reentry"
import { parameters } from "./float-functions"
import { externallyMutableBindings, rootArguments } from "./float-root-inputs"
import { finishJobs, settledPromise, hasSuspension } from "./float-promises"
import { demand, observe } from "./float-demand"
// Bind source symbols, instantiate legal argument aliasings, and lower calls and function bodies.
import { activationCells, constantCall, visitReturns } from "./float-exports"
import { classInputNeedsHistory, classOwnerOf, classResultPermitsAbsence, visitClass } from "./float-class-entries"
import { classModuleHistory } from "./float-class-module"
import { independentClasses } from "./float-class-effects"
import { hoistNamespaces, moduleClassValues } from "./float-class-exports"
import { deferredFiles, hoistCommonJs, isCommonJs, loadCommonJs, runModule } from "./float-commonjs"
import type { ClassHistory } from "./float-class-history"
import type { ClassScope } from "./float-class-scope"
import { bindPattern } from "./float-binding"
import type { TsSourceFile } from "../ast-utils"
import { functionsIn, callGraph, type RecGroup } from "./float-call-graph"
export type { RecGroup }
import type { DataflowProgram } from "../ts-dataflow"
import { compress } from "./float-summary"
import { joinPaths } from "./float-join"
import { choosePath, evaluate, one, step } from "./float-expr"
import { lowerLoop, type LoopStudy } from "./float-loop"
import {
  cloneFlow,
  emptyFlow,
  FloatModel,
  lengthDomain,
  lengthsOf,
  symbolCell,
  THIS_CELL,
  UNDEF,
  value,
  type CallNode,
  type ExprFlow,
  type Flow,
  type FlowState,
  type Fn,
  type Frame,
  type Value,
} from "./float-model"
import { hoistFunctions, runStatements, type StatementHost } from "./float-stmt"
import { unfoldCalls, type RecursiveContext } from "./float-unfold"
import { FALSE, literal } from "./float-terms"
import { symbolConstructor } from "./float-symbols"
import { projectStartup } from "./float-startup"
import type { AutoProofOptions } from "./types"
import { classParameterProperties } from "./float-class-parameters"
// Re-lower an exhausted graph once with smaller path partitions.
// Start from a fresh module store: joining evidence
// from partial and complete executions would mix distinct symbol spaces.
export const lowerProgram = async (prog: DataflowProgram, allFiles: readonly TsSourceFile[], files: ReadonlySet<TsSourceFile>, opts: AutoProofOptions, runtimeRoot?: Fn) => {
  let first: Awaited<ReturnType<typeof lowerGraph>> | undefined = await lowerGraph(prog, allFiles, files, opts, runtimeRoot)
  if (!first.model.exhausted || opts.signal?.aborted) return first
  first = undefined
  return await lowerGraph(prog, allFiles, files, opts, runtimeRoot, true)
}
export type ReplayEntry = { readonly exits?: Flow[]; readonly fn: Fn; readonly prepare: (model: FloatModel, s: FlowState) => Promise<readonly Value[]> }
export const lowerReplay = async (prog: DataflowProgram, sources: readonly TsSourceFile[], opts: AutoProofOptions, entry: ReplayEntry) =>
  (await lowerGraph(prog, sources, new Set(sources), opts, undefined, false, entry)).model
const lowerGraph = async (
  prog: DataflowProgram,
  allFiles: readonly TsSourceFile[],
  files: ReadonlySet<TsSourceFile>,
  opts: AutoProofOptions,
  runtimeRoot?: Fn,
  compact = false,
  replay?: ReplayEntry
): Promise<{ model: FloatModel; studies: LoopStudy[]; groups: RecGroup[]; sources: readonly TsSourceFile[] }> => {
  const local = opts.enabledRuleIds?.size === 1 && opts.enabledRuleIds.has("ts/unreachable-or-assertion-fail")
  const m = new FloatModel(prog, opts, runtimeRoot !== undefined, local && files.size < allFiles.length ? files : undefined)
  m.compactPaths = compact
  // The first pass will be discarded on exhaustion. Do not retain heaps,
  // recursive edges or call the solver for another entry on this pass.
  const restart = () => m.exhausted && !compact && !replay
  m.replayingInput = replay !== undefined
  const { ts } = m
  const { roots, all, symbolGlobal } = await functionsIn(m, allFiles)
  const groups = await callGraph(m, all)
  await moduleWrites(m, allFiles)
  const groupOf = new Map(groups.flatMap((g) => g.functions.map((f) => [f, g] as const)))
  const plan = await entryPlan(m, files, roots, groupOf)
  for (const fn of replay ? all : plan.privateCalls.keys()) m.directHelpers.add(fn)
  const studies: LoopStudy[] = []
  const moduleState = emptyFlow()
  await hoistNamespaces(m, moduleState, allFiles)
  m.hasCommonJs = allFiles.some((sf) => isCommonJs(ts, sf))
  hoistCommonJs(m, moduleState, allFiles)
  if (symbolGlobal) {
    const intrinsic = symbolConstructor(m, moduleState)
    const cell = await symbolCell(m, symbolGlobal)
    if (cell !== undefined) moduleState.cells.set(cell, intrinsic)
  }
  for (const sf of allFiles) await hoistFunctions({ model: m, load: async () => [], invoke: async () => [] }, sf.statements, moduleState)
  const used = new Set<Fn>()
  const contexts = new Map<Fn, RecursiveContext[]>()
  const activeCalls = new Set<string>()
  const host: StatementHost = {
    model: m,
    load: async (sf, s) => await loadCommonJs(host, sf, s),
    loop: async (node, s, frame, label) => await lowerLoop(host, studies, node, s, frame, label),
    staticBlock: async (node, s, lexical, frame) => {
      const scoped: StatementHost = { ...host, lexical, loop: async (n, st, f, label) => await lowerLoop(scoped, studies, n, st, f, label) }
      const code = await runStatements(scoped, node.body.statements, s, frame)
      return code.map((p) => ({
        state: p.state,
        value: p.completion === "throw" ? (p.value ?? UNDEF) : lexical.receiver,
        ...(p.completion === "throw" ? { thrown: true as const } : {}),
      }))
    },
    invoke: async (callee, call, args, s, frame, receiver, packed, scope) => {
      m.reachedCalls.add(call)
      if (scope && "asteriskToken" in callee && callee.asteriskToken) {
        s.gaps.add("class generator requires an explicit iterator model")
        return await one(s, m.unknown("class generator object"))
      }
      if (frame !== undefined && (frame.stack.includes(callee) || (groupOf.has(frame.fn) && groupOf.get(frame.fn) === groupOf.get(callee)))) {
        m.recursion.push({
          call,
          from: frame.fn,
          to: callee,
          args,
          entry: frame.entry,
          before: frame.params,
          beforeLengths: frame.lengths,
          afterLengths: args.map((a) => lengthsOf(a, s)),
          state: cloneFlow(s),
          captured: frame.captured,
          sourceReceiver: frame.receiver,
          sourceScope: frame.scope,
          scope,
          ...(receiver !== undefined ? { receiver } : frame.receiver !== undefined && ts.isArrowFunction(callee) ? { receiver: frame.receiver } : {}),
          changedCapture: [...(m.writes.get(frame.fn) ?? [])].some((id) => {
            const prior = frame.captured.get(id)
            return prior !== undefined && (prior.kind === "ref" || s.cells.get(id) !== prior)
          }),
        })
        const edge = m.recursion.at(-1)!
        const key = constantCall(callee, args, replay ? s : undefined)
        // Execute exact finite prefixes. Restore the caller's own activation
        // after an inlined return, preserving any writes to captured cells.
        if (
          key !== undefined &&
          !activeCalls.has(key) &&
          frame.depth < 24 &&
          s.effects === frame.entry.effects &&
          !edge.changedCapture &&
          callee.parameters.every((p) => ts.isIdentifier(p.name)) &&
          !(ts.getCombinedModifierFlags(callee) & ts.ModifierFlags.Async)
        ) {
          activeCalls.add(key)
          const locals = await activationCells(m, callee)
          const entering = cloneFlow(s)
          for (const name of locals) entering.cells.delete(name)
          const calls = await execute(callee, args, entering, frame, true, receiver, packed, scope, call)
          activeCalls.delete(key)
          if (calls.length && calls.every((p) => !p.state.gaps.size)) m.inlinedEdges.add(edge)
          return calls.map((p) => {
            for (const name of locals) {
              const old = s.cells.get(name)
              if (old) p.state.cells.set(name, old)
              else p.state.cells.delete(name)
            }
            return { state: p.state, value: p.value ?? UNDEF, ...(p.completion === "throw" ? { thrown: true as const } : {}) }
          })
        }
        await m.opaqueEffects(s, "recursive call", args, false)
        s.concrete = false
        return await one(s, m.unknown("recursive result"))
      }
      if ((frame?.depth ?? 0) >= 6) {
        s.gaps.add("interprocedural call depth exhausted")
        await m.opaqueEffects(s, "call depth limit", args, false)
        return await one(s, m.unknown("call depth limit"))
      }
      const asynchronously = (ts.getCombinedModifierFlags(callee) & ts.ModifierFlags.Async) !== 0
      const detached = asynchronously && !ts.isAwaitExpression(call.parent)
      if (detached && hasSuspension(m, callee)) {
        const isolated = cloneFlow(s)
        isolated.concrete = false
        await execute(callee, args, isolated, frame, true, receiver, packed, scope, call)
        await m.opaqueEffects(s, "unawaited async call", [...args, value({ kind: "fn", fn: callee })], false)
        return await one(s, m.unknown("unawaited async result"))
      }
      const before = m.obligations.length
      plan.enter(call, callee)
      const paths = compress(m, joinPaths(await execute(callee, args, s, frame, true, receiver, packed, scope, call)))
      const more = m.obligations.slice(before).filter((o) => o.code === "ts/div-by-zero" || o.code === "ts/bounds-out-of-range")
      for (const o of more) {
        if (o.callerOnly || o.node.getSourceFile() === call.getSourceFile()) continue
        m.obligations.push({ ...o, node: call, callerOnly: true, message: `Call \`${call.getText()}\` reaches \`${o.node.getText()}\`: ${o.message}` })
      }
      if (asynchronously) return await mapAsync(paths, async (p) => ({ state: p.state, value: await settledPromise(m, p.state, p.value ?? UNDEF, call, p.completion === "throw") }))
      return paths.map((p) => ({
        state: p.state,
        value: p.value ?? UNDEF,
        ...(p.completion === "throw" ? { thrown: true as const } : {}),
      }))
    },
  }

  const execute = async (
    fn: Fn,
    args: readonly Value[],
    s: FlowState,
    parent?: Frame,
    secondary = false,
    receiver?: Value,
    packed = false,
    scope?: ClassScope,
    invocation?: CallNode
  ): Promise<Flow[]> => {
    if (fn.body === undefined || !m.canStep(s)) return [{ state: s, completion: "next", value: m.unknown("function body unavailable") }]
    used.add(fn)
    const input = cloneFlow(s)
    if (await someAsync(args, async (a) => await classInputNeedsHistory(m, input, a))) input.concrete = false
    const ownReceiver = receiver ?? (ts.isArrowFunction(fn) ? parent?.receiver : undefined)
    if (secondary && parent && groupOf.has(fn)) {
      const list = contexts.get(fn) ?? []
      list.push({ state: cloneFlow(input), receiver: ownReceiver, scope })
      contexts.set(fn, list)
    }
    input.cells.set(THIS_CELL, ownReceiver ?? UNDEF)
    const frame: Frame = {
      entry: s,
      fn,
      params: args,
      lengths: args.map((a) => lengthsOf(a, input)),
      stack: [...(parent?.stack ?? []), fn],
      depth: (parent?.depth ?? -1) + 1,
      secondary,
      captured: input.cells.fork(),
      ...(m.compareInput && invocation ? { invocation } : {}),
      ...(ownReceiver !== undefined ? { receiver: ownReceiver } : {}),
      ...(scope !== undefined ? { scope } : {}),
    }
    if (fn.name !== undefined && ts.isIdentifier(fn.name) && (!input.startupProjection || ts.isFunctionExpression(fn))) {
      const id = await symbolCell(m, fn.name)
      if (id !== undefined) input.cells.set(id, value({ kind: "fn", fn }))
    }
    let states: ExprFlow[] = [{ state: input, value: UNDEF }]
    for (const [i, p] of parameters(ts, fn).entries()) {
      states = await flatMapAsync(states, async (path): Promise<ExprFlow[]> => {
        if (path.thrown) return [path]
        const arg = args[i] ?? UNDEF
        const initial = p.initializer
        const assign = async (state: FlowState, item: Value) => await bindPattern(host, state, p.name, item, frame)
        if (p.dotDotDotToken !== undefined) {
          // A root rest parameter is an arbitrary array. Inlined calls have
          // the actual argument sequence, including its concrete arity.
          if (!secondary || packed) return await assign(path.state, arg)
          const fields = new Map(args.slice(i).map((a, index) => [String(index), a]))
          return await assign(path.state, m.allocate(path.state, "array", p.name.getText(), { fields, length: literal(fields.size) }))
        }
        if (initial === undefined) return await assign(path.state, arg)
        return await choosePath(
          path.state,
          observe(arg).undef,
          async (st) => await step(await evaluate(host, initial, st, frame), assign),
          async (st) => await assign(st, value(arg, arg.nil, FALSE))
        )
      })
    }
    const body = fn.body
    const exits = await flatMapAsync(states, async (st): Promise<Flow[]> => {
      if (st.thrown) return [{ state: st.state, completion: "throw", value: st.value }]
      if (ts.isConstructorDeclaration(fn) && !(ownReceiver?.kind === "ref" && st.state.heap.get(ownReceiver.id)?.classObject?.definition.errorInit))
        await classParameterProperties(m, st.state, fn, ownReceiver)
      if (ts.isBlock(body)) return await runStatements(host, body.statements, st.state, frame)
      return (await evaluate(host, body, st.state, frame)).map((p) => ({ state: p.state, completion: p.thrown ? "throw" : "return", value: p.value }))
    })
    if (!secondary) {
      const optionalResult = await classResultPermitsAbsence(m, fn)
      for (const exit of exits) {
        if (exit.value) {
          if (exit.completion === "return" && optionalResult) observe(exit.value)
          else demand(exit.state, exit.value)
        }
        await finishJobs(host, exit.state)
      }
    }
    for (const exit of exits) {
      const prior = s.cells.get(THIS_CELL)
      if (prior) exit.state.cells.set(THIS_CELL, prior)
      else exit.state.cells.delete(THIS_CELL)
    }
    return exits
  }

  // Initialize module bindings before checking exported entry points.
  let modules: FlowState[] = [moduleState]
  const deferred = deferredFiles(prog, allFiles)
  for (const sf of allFiles) {
    if (opts.signal?.aborted) break
    if (deferred.has(sf)) continue
    m.steps = m.loopCount = 0
    const loaded = isCommonJs(ts, sf)
      ? (await flatMapAsync(modules, async (s) => await loadCommonJs(host, sf, s))).filter((p) => !p.thrown)
      : (await runModule(host, sf, modules)).filter((p) => p.completion === "next")
    modules = loaded.map((p) => p.state)
  }
  if (!modules.length && !opts.signal?.aborted) {
    // No modeled path completes startup. Keep every function in the report.
    moduleState.gaps.add("module initialization throws on every modeled path")
    modules = [moduleState]
  }
  for (const [cell, v] of moduleState.cells) if (v.kind === "fn") m.moduleCells.set(cell, v)

  if (replay) {
    // One explicit input trace starts from the real startup store. Its finite
    // observations never participate in universal proof discharge.
    m.replayStarted = true
    for (const s of modules) {
      if (opts.signal?.aborted) break
      m.steps = m.loopCount = 0
      const returned = await execute(replay.fn, await replay.prepare(m, s), s, undefined, true)
      replay.exits?.push(...returned)
    }
    return { model: m, studies, groups, sources: allFiles }
  }
  const written = new Set([...m.writes.values()].flatMap((ids) => [...ids]))
  // assignedCells includes bases of property writes. Changing the
  // elements of a const typed array cannot replace its binding.
  const immutable = new Set<string>()
  for (const sf of allFiles)
    for (const stmt of sf.statements) {
      if (!ts.isVariableStatement(stmt) || !(stmt.declarationList.flags & ts.NodeFlags.Const)) continue
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer || !ts.isNewExpression(decl.initializer)) continue
        const id = await symbolCell(m, decl.name)
        if (id && written.has(id)) immutable.add(id)
      }
    }
  const rootSet = new Set(roots)
  const incompleteRoots = new Set<Fn>()
  const mutableBindings = new WeakMap<FlowState, Set<number>>()
  const independent = new WeakMap<FlowState, ReadonlySet<number>>()
  const classReplay = runtimeRoot !== undefined && classOwnerOf(m, runtimeRoot) !== undefined
  const runEntries = async (
    module: FlowState,
    snapshot: FlowState,
    entries: readonly Fn[],
    exportedClasses: boolean,
    history?: ClassHistory,
    collect?: (s: FlowState) => Promise<unknown>
  ): Promise<void> => {
    const mutable = mutableBindings.get(module) ?? (await externallyMutableBindings(m, all, module))
    mutableBindings.set(module, mutable)
    const finished: Flow[] = []
    // A nested return can visit further callables on the same paths.
    // After the whole public entry finishes, only its module transitions
    // and any concrete replay stores need to outlive the entry.
    const flush = async () => {
      if (collect && !restart()) for (const path of finished) await collect(path.state)
      finished.length = 0
    }
    const activeClasses = new Set<number>()
    const enterReturned = async (fn: Fn, state: FlowState, receiver?: Value, head?: readonly Value[], scope?: ClassScope) => {
      const outcomes = await flatMapAsync(
        await rootArguments(m, fn, state, head),
        async (args) => await execute(fn, args.args, args.state, undefined, false, receiver, false, scope)
      )
      finished.push(...outcomes)
      return outcomes
    }
    const expose = async (root: Value, state: FlowState, stack: readonly Fn[]) => {
      if (root.kind !== "ref" || activeClasses.has(root.id)) return
      activeClasses.add(root.id)
      finished.push(
        ...(await visitClass(
          host,
          cloneFlow(state),
          root,
          rootArguments,
          async (fn, args, next, self, scope) => await execute(fn, args, next, undefined, false, self, false, scope),
          async (outcomes, stack) => {
            const begin = finished.length
            await visitReturns(m, outcomes, enterReturned, stack, expose)
            return finished.slice(begin)
          },
          stack,
          classReplay ? runtimeRoot : undefined
        ))
      )
      activeClasses.delete(root.id)
    }
    const coverage = plan.begin()
    for (const fn of entries) {
      if (opts.signal?.aborted || restart()) break
      if (!files.has(fn.getSourceFile()) && !groupOf.get(fn)?.functions.some((peer) => files.has(peer.getSourceFile()))) continue
      if (coverage.covered(fn)) {
        coverage.finish(fn)
        continue
      }
      m.steps = m.loopCount = 0
      const initial = cloneFlow(snapshot)
      if (m.directHelpers.has(fn)) initial.concrete = false
      if (!rootSet.has(fn)) {
        initial.concrete = false
        // An independently entered closure has no concrete registration
        // history. At suspension, a sibling may still write a shared cell.
        const retained = new Set(initial.escapedFns)
        for (let cur = fn, owner = m.enclosing.get(cur); owner; cur = owner, owner = m.enclosing.get(cur))
          for (const peer of m.callbacks.get(owner) ?? []) if (peer !== cur) retained.add(peer)
        initial.escapedFns = retained
      }
      const sharedRefs = new Set(initial.escapedRefs)
      for (const id of mutable) {
        const stored = initial.heap.get(id)
        if (stored === undefined || stored.classObject || history?.tracksRef(id)) continue
        sharedRefs.add(id)
        const object = initial.heap.edit(id)
        delete object.view
        object.fields.clear()
        delete object.computed
        delete object.getters
        object.entries.clear()
        object.indexes.length = 0
        delete object.cardinality
        object.mapCleared = false
        object.epoch++
        if (object.length !== undefined) {
          object.length = m.fresh(`${object.label}.length after prior calls`, "Float64", false)
          object.dense = m.fresh(`${object.label} is dense after prior calls`, "Bool", false)
          initial.domains.push(lengthDomain(object.length, object.typedArrayLimit))
        }
      }
      initial.escapedRefs = sharedRefs
      for (const id of written) {
        if (!history?.tracksBinding(id) && initial.cells.has(id) && initial.cells.get(id)?.kind !== "fn") {
          const current = initial.cells.get(id)
          // Retain identity only after widening the mutable store, including
          // its length. A detached view can have length zero.
          if (immutable.has(id) && current?.kind === "ref" && mutable.has(current.id) && !history?.tracksRef(current.id) && initial.heap.get(current.id)?.typedArrayKind) continue
          initial.cells.set(id, m.unknown(`mutable module or captured binding ${id.split(":").at(-1)}`))
        }
      }
      let complete = true
      for (const root of await rootArguments(m, fn, initial)) {
        const exits = await execute(fn, root.args, root.state)
        finished.push(...exits)
        if (runtimeRoot === undefined || classReplay) await visitReturns(m, exits, enterReturned, [fn], expose)
        if (!exits.length || exits.some((e) => e.state.gaps.size > 0)) complete = false
      }
      if (complete) coverage.finish(fn)
      else incompleteRoots.add(fn)
      if (incompleteRoots.has(fn)) m.roots.delete(fn)
      else m.roots.add(fn)
      await flush()
    }
    // A startup gap is inherited by every branch of this store. Such a
    // store can supply incomplete diagnostics at the selected class
    // boundaries, but no induction fact or witness to a different module.
    // Re-exports are still resolved by moduleClassValues.
    if (exportedClasses && !restart())
      for (const sf of module.gaps.size ? files : allFiles) {
        for (const cls of await moduleClassValues(m, snapshot, sf)) {
          if (restart()) return
          if (!files.has(sf) && cls.kind === "ref" && independent.get(module)?.has(cls.id)) continue
          m.steps = m.loopCount = 0
          await expose(cls, snapshot, [])
          await flush()
        }
      }
  }
  if (runtimeRoot !== undefined && !classReplay) {
    const incomplete = modules.filter((mod) => mod.gaps.size)
    for (const module of modules) if (!module.gaps.size) await runEntries(module, module, [runtimeRoot], false)
    if (incomplete.length) {
      const projected = await projectStartup(host, allFiles, incomplete)
      await runEntries(projected, projected, [runtimeRoot], false)
    }
    return { model: m, studies, groups, sources: allFiles }
  }
  for (const module of modules) {
    if (restart()) break
    if (module.gaps.size) await runEntries(module, module, [], true)
    else {
      const hidden = await independentClasses(m, module, files, allFiles)
      independent.set(module, hidden)
      await classModuleHistory(host, module, hidden.size > 0, async (s, history, collect) => await runEntries(module, s, plan.order, true, history, collect))
    }
  }
  if (restart()) return { model: m, studies, groups, sources: allFiles }
  const incomplete = modules.filter((module) => module.gaps.size > 0)
  const projected = incomplete.length ? await projectStartup(host, allFiles, incomplete) : undefined
  if (projected) await runEntries(projected, projected, plan.order, false)
  // An inner declaration may be exported through an opaque callback or an object.
  // Analyze unvisited bodies, but mark captures whose runtime values are unknown.
  const unvisited = all.filter((fn) => !used.has(fn) && !classOwnerOf(m, fn) && groupOf.has(fn))
  for (const module of modules) if (!module.gaps.size) await runEntries(module, module, unvisited, false)
  if (projected) await runEntries(projected, projected, unvisited, false)
  if (!restart()) await unfoldCalls(m, groups, contexts, execute, rootArguments)
  if (opts.enabledRuleIds && !opts.enabledRuleIds.has("ts/non-termination")) m.recursion.length = 0
  return { model: m, studies, groups, sources: allFiles }
}
