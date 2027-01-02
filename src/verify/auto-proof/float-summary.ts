// At large fan-outs keep concrete paths for witness replay and a sound
// union for the rest. A discarded binding is always an unknown value,
// never undefined or the value of a representative execution.
import { cloneFlow, value, UNDEF, type Flow, type FlowState, type FloatModel, type Value } from "./float-model"
import { emptyStorage, type StoredObject } from "./float-heap-store"
import { contentsOf } from "./float-cells"
import { sameStore } from "./float-join"
import { any, literal, term, type Term } from "./float-terms"
import { DomainHistory } from "./float-domain-history"
import type { JsPropertyKey } from "./float-symbols"

const common = <T>(xs: readonly (readonly T[])[]) => {
  const head = xs[0]!
  let n = 0
  while (n < head.length && xs.every((x) => x[n] === head[n])) n++
  return head.slice(0, n)
}

const termUnion = (m: FloatModel, s: FlowState, name: string, terms: readonly Term[]): Term => {
  const first = terms[0]!
  if (terms.every((t) => t === first || (t.kind === "literal" && first.kind === "literal" && Object.is(t.value, first.value)))) return first
  const sym = m.fresh(name, first.sort, false)
  if (first.sort === "Float64" && terms.every((t) => t.kind === "literal")) {
    const options = [...new Set(terms.map((t) => (Object.is(t.value, -0) ? "-0" : String(t.value))))]
    if (options.length <= 32) s.domains.push(any(options.map((v) => term("same", sym, literal(Number(v))))))
  }
  return sym
}

const union = (m: FloatModel, s: FlowState, key: string, values: readonly (Value | undefined)[]): Value => {
  const first = values[0]
  if (first && values.every((v) => v === first)) return first
  if (!first || !values.every((v) => v !== undefined)) return m.unknown("conditional binding " + key)
  const nil = termUnion(
    m,
    s,
    key + " is null",
    values.map((v) => v.nil)
  )
  const undef = termUnion(
    m,
    s,
    key + " is undefined",
    values.map((v) => v.undef)
  )
  if ((first.kind === "number" || first.kind === "bool") && values.every((v) => v.kind === first.kind)) {
    return value(
      {
        kind: first.kind,
        scalar: termUnion(
          m,
          s,
          key,
          values.flatMap((v) => (v.kind === "number" || v.kind === "bool" ? [v.scalar] : []))
        ),
      },
      nil,
      undef
    )
  }
  if (first.kind === "ref" && values.every((v) => v.kind === "ref" && v.id === first.id)) return value(first, nil, undef)
  if (first.kind === "symbol" && values.every((v) => v.kind === "symbol"))
    return value(first.key !== undefined && values.every((v) => v.key === first.key) ? first : { kind: "symbol" }, nil, undef)
  if (first.kind === "fn" && values.every((v) => v.kind === "fn" && v.fn === first.fn && v.allocation === first.allocation)) return value(first, nil, undef)
  if (first.kind === "string" && values.every((v) => v.kind === "string")) {
    if (first.text !== undefined && values.every((v) => v.text === first.text)) return value(first, nil, undef)
    const length = termUnion(
      m,
      s,
      key + ".length",
      values.map((v) => v.length)
    )
    return value({ kind: "string", key: "join:" + m.nextValue++, length }, nil, undef)
  }
  if (values.some((v) => v.kind === "fn")) s.gaps.add("indirect call has several possible function targets")
  return value(m.unknown(key), nil, undef)
}

const unionEscapes = <T>(first: ReadonlySet<T>, sets: readonly ReadonlySet<T>[]): ReadonlySet<T> => {
  let more: Set<T> | undefined
  for (const set of sets)
    if (set !== first)
      for (const key of set) {
        if (!first.has(key)) (more ??= new Set(first)).add(key)
      }
  return more ?? first
}

const summarize = (m: FloatModel, paths: readonly Flow[]): Flow => {
  const states = paths.map((p) => p.state)
  const head = paths[0]!
  const state: FlowState = {
    ...cloneFlow(head.state),
    unresolvedImports: states.some((s) => s.unresolvedImports) ? new Set(states.flatMap((s) => (s.unresolvedImports ? [...s.unresolvedImports] : []))) : undefined,
    concrete: false,
    domains: DomainHistory.common(states.map((s) => s.domains)),
    facts: common(states.map((s) => s.facts)),
    edits: common(states.map((s) => s.edits)),
    loopFacts: common(states.map((s) => s.loopFacts)),
    notes: common(states.map((s) => s.notes)),
    gaps: new Set(states.flatMap((s) => [...s.gaps])),
    escapedFns: unionEscapes(
      head.state.escapedFns,
      states.map((s) => s.escapedFns)
    ),
    escapedRefs: unionEscapes(
      head.state.escapedRefs,
      states.map((s) => s.escapedRefs)
    ),
    effects: states.reduce((count, s) => Math.max(count, s.effects), 0) + 1,
  }
  if (states.some((s) => s.jobs !== head.state.jobs)) {
    delete state.jobs
    state.gaps.add("several pending reaction queues at this join")
  }
  const changedCells = new Set<string>()
  const shared = states.every((branch) => head.state.cells.raw.changesFrom(branch.cells.raw, changedCells) !== undefined)
  const stores = states.map((s) => (shared ? s.cells.raw : s.cells.raw.snapshot()))
  if (!shared) {
    // Compaction can disconnect parent pointers. Include every binding
    // in first-occurrence order, not only the last sparse update.
    changedCells.clear()
    for (const store of stores) for (const key of store.keys()) changedCells.add(key)
  }
  for (const k of changedCells) {
    const first = stores[0]!.get(k)
    let changed = false,
      missing = !first,
      deferred = first?.kind === "deferred"
    for (let i = 1; i < stores.length; i++) {
      const cell = stores[i]!.get(k)
      if (cell === first) continue
      changed = true
      if (!cell) missing = true
      if (cell?.kind !== "deferred") deferred = false
    }
    if (!changed) continue
    if (missing) state.cells.invalidate(m, k, "missing")
    // Distinct deferred writes always have distinct presence symbols.
    // A mixed group can share one through a value copy: use normal union.
    else if (deferred) state.cells.invalidate(m, k, "joined")
    else
      state.cells.set(
        k,
        union(
          m,
          state,
          k,
          stores.map((store) => contentsOf(store.get(k)!))
        )
      )
  }
  const changedObjects = new Set<number>()
  const sharedHeap = states.every((branch) => head.state.heap.changesFrom(branch.heap, changedObjects) !== undefined)
  const objects = sharedHeap ? changedObjects : [...head.state.heap].map(([id]) => id)
  // Widen each object once. Most calls invalidate entire stores,
  // leaving no fields or entries to visit. Gather the join metadata in
  // one pass, preserving order and the original term unions below.
  const versions: StoredObject[] = []
  for (const id of objects) {
    const store = state.heap.get(id)
    if (store === undefined) continue
    versions.length = 0
    let equal = true,
      frozen = true,
      dense = true,
      sized = true,
      accessors = false,
      hasFields = false,
      unknown = false,
      epoch = store.epoch
    for (const s of states) {
      const o = s.heap.get(id)
      if (!o) break
      versions.push(o)
      equal &&= sameStore(store, o)
      frozen &&= !!o.frozen
      sized &&= o.cardinality !== undefined
      dense &&= o.dense === store.dense
      accessors ||= !!o.getters?.size
      hasFields ||= o.fields.size > 0
      unknown ||= !!o.classUnknownFields
      epoch = Math.max(epoch, o.epoch)
    }
    if (versions.length !== states.length) {
      state.heap.delete(id)
      continue
    }
    if (equal) continue
    if (accessors) state.gaps.add("conditional accessors on a joined object")
    const fields = hasFields ? new Map<JsPropertyKey, Value>() : undefined
    if (fields)
      for (const key of new Set(versions.flatMap((o) => [...o.fields.keys()])))
        fields.set(
          key,
          union(
            m,
            state,
            store.label + "." + String(key),
            versions.map((o) => (o.computed ? undefined : o.fields.get(key)))
          )
        )
    const fresh = {
      ...store,
      ...(store.classObject &&
      versions.some((o) => o.classInvalidated || o.classObject !== store.classObject || o.classMembers !== store.classMembers || o.classUnknownFields !== store.classUnknownFields)
        ? { classInvalidated: true }
        : {}),
      ...(unknown ? { classUnknownFields: [...new Set(versions.flatMap((o) => o.classUnknownFields ?? []))] } : {}),
      epoch: epoch + 1,
      ...emptyStorage,
      ...(fields ? { fields } : {}),
      openFields: true,
      mapCleared: false,
      written: true,
      dense: dense
        ? store.dense
        : termUnion(
            m,
            state,
            "joined density",
            versions.map((o) => o.dense)
          ),
      frozen,
    }
    if (sized)
      fresh.cardinality = termUnion(
        m,
        state,
        store.label + ".size",
        versions.map((o) => o.cardinality!)
      )
    else delete fresh.cardinality
    delete fresh.computed
    delete fresh.view
    delete fresh.enumeration
    if (fresh.length) {
      fresh.length = termUnion(
        m,
        state,
        store.label + ".length",
        versions.map((o) => o.length!)
      )
      state.domains.pushLength(fresh.length, fresh.typedArrayLimit)
    }
    state.heap.set(id, fresh)
  }
  return {
    ...head,
    state,
    ...(paths.some((p) => p.value)
      ? {
          value: union(
            m,
            state,
            "result",
            paths.map((p) => p.value ?? UNDEF)
          ),
        }
      : {}),
  }
}

export const compress = (m: FloatModel, paths: Flow[], limit = m.pathLimit): Flow[] => {
  if (paths.length <= limit) return paths
  // An unsupported operation in one arm must not contaminate every
  // predecessor of later statements, even where the path budget is tight.
  const groups = Map.groupBy(paths, (p) => p.completion + ":" + (p.label ?? "") + ":" + p.state.catchDepth + ":" + (m.compactPaths && p.state.gaps.size > 0))
  return [...groups.values()].flatMap((group) => {
    if (group.length <= limit) return group
    const witness = group.filter((p) => p.state.concrete && !p.state.gaps.size)
    const representatives = new Set([witness[0], witness.at(-1)].slice(0, limit - 1))
    return [
      ...group.filter((p) => representatives.has(p)),
      summarize(
        m,
        group.filter((p) => !representatives.has(p))
      ),
    ]
  })
}
