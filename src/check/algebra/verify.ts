// lemmascript-exempt(io-adapter): P5 runtime algebraic law checker (Undo/Redo, optimistic, collections, validation/schema, CRDT, currency safety).
import { isAlgebraClean, isPaginationConserved, isSubsetSizeValid } from "./rules"
import type {
  AlgebraLawReport,
  AlgebraLawSuite,
  AlgebraViolation,
  CollectionViewSpec,
  CrdtSpec,
  CurrencyCheckResult,
  CurrencyCheckSpec,
  OptimisticSpec,
  UndoRedoSpec,
  ValidationSchemaSpec,
} from "./types"

const safeStringify = (value: unknown): string => {
  try {
    return JSON.stringify(value, (_, v: unknown) => (typeof v === "bigint" ? `${v.toString()}n` : v))
  } catch {
    return String(value)
  }
}

const defaultEquals = (a: unknown, b: unknown): boolean => Object.is(a, b) || safeStringify(a) === safeStringify(b)

/** Validate that a currency minor-unit value is either a `bigint` or a finite safe integer. */
export const checkCurrencyValue = (value: number | bigint): CurrencyCheckResult => {
  if (typeof value === "bigint") return { ok: true }
  if (typeof value !== "number" || !Number.isFinite(value)) {
    return { ok: false, reason: `Currency value ${String(value)} is not finite.` }
  }
  if (!Number.isSafeInteger(value)) {
    return { ok: false, reason: `Currency value ${String(value)} is not a safe integer (use integer minor units or bigint).` }
  }
  return { ok: true }
}

/** Validate currency arithmetic against IEEE-754 safe-integer overflow (bigint is always exact). */
export const checkCurrencyOperation = (left: number | bigint, op: "add" | "sub" | "mul", right: number | bigint): CurrencyCheckResult => {
  const lCheck = checkCurrencyValue(left)
  if (!lCheck.ok) return lCheck
  const rCheck = checkCurrencyValue(right)
  if (!rCheck.ok) return rCheck
  if (typeof left === "bigint" || typeof right === "bigint") return { ok: true }
  const result = op === "add" ? left + right : op === "sub" ? left - right : left * right
  if (!Number.isSafeInteger(result)) {
    return { ok: false, reason: `Currency ${op}(${left}, ${right}) = ${result} overflows Number.isSafeInteger.` }
  }
  return { ok: true }
}

/** Verify Undo/Redo inverse and redo round-trip laws. */
export const checkUndoRedoLaw = <TState, TAction>(spec: UndoRedoSpec<TState, TAction>): AlgebraViolation[] => {
  const eq = spec.equals ?? defaultEquals
  const violations: AlgebraViolation[] = []
  for (const state of spec.states) {
    for (const action of spec.actions) {
      const after = spec.apply(state, action)
      const undone = spec.undo(after)
      if (!eq(undone, state)) {
        violations.push({
          law: "undo-redo",
          name: spec.name,
          message: `undo(apply(s, a)) !== s`,
          counterexample: `s=${safeStringify(state)}, a=${safeStringify(action)}, undone=${safeStringify(undone)}`,
        })
        return violations
      }
      const redone = spec.redo(undone)
      if (!eq(redone, after)) {
        violations.push({
          law: "undo-redo",
          name: spec.name,
          message: `redo(undo(apply(s, a))) !== apply(s, a)`,
          counterexample: `s=${safeStringify(state)}, a=${safeStringify(action)}, redone=${safeStringify(redone)}, after=${safeStringify(after)}`,
        })
        return violations
      }
    }
  }
  return violations
}

/** Verify optimistic rollback exactness and local/remote op confluence. */
export const checkOptimisticLaw = <TState, TOp>(spec: OptimisticSpec<TState, TOp>): AlgebraViolation[] => {
  const eq = spec.equals ?? defaultEquals
  const violations: AlgebraViolation[] = []
  for (const state of spec.states) {
    for (const localOp of spec.localOps) {
      const applied = spec.apply(state, localOp)
      const rolled = spec.rollback(applied, localOp)
      if (!eq(rolled, state)) {
        violations.push({
          law: "optimistic-rollback",
          name: spec.name,
          message: `rollback(apply(s, localOp), localOp) !== s`,
          counterexample: `s=${safeStringify(state)}, op=${safeStringify(localOp)}, rolled=${safeStringify(rolled)}`,
        })
        return violations
      }
      for (const remoteOp of spec.remoteOps) {
        const localFirst = spec.apply(spec.apply(state, localOp), remoteOp)
        const remoteFirst = spec.apply(spec.apply(state, remoteOp), localOp)
        if (!eq(localFirst, remoteFirst)) {
          violations.push({
            law: "optimistic-confluence",
            name: spec.name,
            message: `Local and remote ops do not commute (confluence violated).`,
            counterexample: `localFirst=${safeStringify(localFirst)}, remoteFirst=${safeStringify(remoteFirst)}`,
          })
          return violations
        }
      }
    }
  }
  return violations
}

const multisetCounts = (keys: readonly string[]): Map<string, number> => {
  const map = new Map<string, number>()
  for (const k of keys) map.set(k, (map.get(k) ?? 0) + 1)
  return map
}

const sameMultiset = (a: readonly string[], b: readonly string[]): boolean => {
  if (a.length !== b.length) return false
  const ma = multisetCounts(a)
  const mb = multisetCounts(b)
  if (ma.size !== mb.size) return false
  for (const [k, count] of ma) {
    if (mb.get(k) !== count) return false
  }
  return true
}

/** Verify filter, sort, selection, and pagination conservation laws. */
export const checkCollectionLaw = <TItem>(spec: CollectionViewSpec<TItem>): AlgebraViolation[] => {
  const violations: AlgebraViolation[] = []
  const sourceKeys = spec.items.map(spec.keyOf)
  const sourceSet = new Set(sourceKeys)
  let current = spec.items

  if (spec.filter !== undefined) {
    const filtered = spec.filter(spec.items)
    const filteredKeys = filtered.map(spec.keyOf)
    const outside = filteredKeys.find((k: string) => !sourceSet.has(k))
    if (outside !== undefined || !isSubsetSizeValid(filteredKeys.length, sourceKeys.length)) {
      violations.push({
        law: "collection-filter",
        name: spec.name,
        message: "Filter introduced item(s) not present in source collection.",
        counterexample: outside ?? `len=${filteredKeys.length}>${sourceKeys.length}`,
      })
    } else {
      const twice = spec.filter(filtered).map(spec.keyOf)
      if (safeStringify(twice) !== safeStringify(filteredKeys)) {
        violations.push({
          law: "collection-filter",
          name: spec.name,
          message: "Filter is not idempotent: filter(filter(xs)) !== filter(xs).",
          counterexample: `once=${safeStringify(filteredKeys)}, twice=${safeStringify(twice)}`,
        })
      }
    }
    current = filtered
  }

  if (spec.sort !== undefined) {
    const baseKeys = current.map(spec.keyOf)
    const sorted = spec.sort(current)
    const sortedKeys = sorted.map(spec.keyOf)
    if (!sameMultiset(baseKeys, sortedKeys)) {
      violations.push({
        law: "collection-sort",
        name: spec.name,
        message: "Sort did not preserve collection items (not a permutation).",
        counterexample: `base=${safeStringify(baseKeys)}, sorted=${safeStringify(sortedKeys)}`,
      })
    } else {
      const sortedTwice = spec.sort(sorted).map(spec.keyOf)
      if (safeStringify(sortedTwice) !== safeStringify(sortedKeys)) {
        violations.push({
          law: "collection-sort",
          name: spec.name,
          message: "Sort is not idempotent: sort(sort(xs)) !== sort(xs).",
          counterexample: `once=${safeStringify(sortedKeys)}, twice=${safeStringify(sortedTwice)}`,
        })
      }
    }
    current = sorted
  }

  if (spec.select !== undefined) {
    const visibleSet = new Set(current.map(spec.keyOf))
    const selected = spec.select(current)
    const ghost = selected.find((k: string) => !visibleSet.has(k))
    if (ghost !== undefined) {
      violations.push({
        law: "collection-selection",
        name: spec.name,
        message: `Selection contains ghost key "${ghost}" absent from visible collection.`,
        counterexample: ghost,
      })
    }
  }

  if (spec.paginate !== undefined) {
    const pageSize = spec.pageSize ?? 10
    const pages = spec.paginate(current, pageSize)
    const flatKeys: string[] = []
    const seen = new Set<string>()
    let duplicate: string | undefined
    for (const page of pages) {
      for (const item of page) {
        const key = spec.keyOf(item)
        if (seen.has(key) && duplicate === undefined) duplicate = key
        seen.add(key)
        flatKeys.push(key)
      }
    }
    const expectedKeys = current.map(spec.keyOf)
    if (duplicate !== undefined) {
      violations.push({
        law: "collection-pagination",
        name: spec.name,
        message: `Pagination duplicated key "${duplicate}" across pages.`,
        counterexample: duplicate,
      })
    } else if (!isPaginationConserved(flatKeys.length, expectedKeys.length) || !sameMultiset(flatKeys, expectedKeys)) {
      violations.push({
        law: "collection-pagination",
        name: spec.name,
        message: "Pagination lost or invented items relative to the filtered/sorted list.",
        counterexample: `paged=${safeStringify(flatKeys)}, expected=${safeStringify(expectedKeys)}`,
      })
    }
  }

  return violations
}

/** Verify runtime validation agrees with declarative schema acceptance on all samples. */
export const checkValidationSchemaLaw = <TInput>(spec: ValidationSchemaSpec<TInput>): AlgebraViolation[] => {
  const violations: AlgebraViolation[] = []
  for (const sample of spec.samples) {
    const v = spec.validate(sample)
    const s = spec.schemaAccepts(sample)
    if (v !== s) {
      violations.push({
        law: "validation-schema",
        name: spec.name,
        message: `Validation (${String(v)}) disagrees with schema (${String(s)}).`,
        counterexample: safeStringify(sample),
      })
      return violations
    }
  }
  return violations
}

/** Verify CRDT join-semilattice laws: commutativity, associativity, and idempotence. */
export const checkCrdtMergeLaw = <TReplica>(spec: CrdtSpec<TReplica>): AlgebraViolation[] => {
  const eq = spec.equals ?? defaultEquals
  const violations: AlgebraViolation[] = []
  for (const a of spec.replicas) {
    const self = spec.merge(a, a)
    if (!eq(self, a)) {
      violations.push({
        law: "crdt-merge",
        name: spec.name,
        message: "CRDT merge is not idempotent: merge(a, a) !== a.",
        counterexample: `a=${safeStringify(a)}, self=${safeStringify(self)}`,
      })
      return violations
    }
    for (const b of spec.replicas) {
      const ab = spec.merge(a, b)
      const ba = spec.merge(b, a)
      if (!eq(ab, ba)) {
        violations.push({
          law: "crdt-merge",
          name: spec.name,
          message: "CRDT merge is not commutative: merge(a, b) !== merge(b, a).",
          counterexample: `ab=${safeStringify(ab)}, ba=${safeStringify(ba)}`,
        })
        return violations
      }
      for (const c of spec.replicas) {
        const left = spec.merge(ab, c)
        const right = spec.merge(a, spec.merge(b, c))
        if (!eq(left, right)) {
          violations.push({
            law: "crdt-merge",
            name: spec.name,
            message: "CRDT merge is not associative: merge(merge(a, b), c) !== merge(a, merge(b, c)).",
            counterexample: `left=${safeStringify(left)}, right=${safeStringify(right)}`,
          })
          return violations
        }
      }
    }
  }
  return violations
}

const checkCurrencySpec = (spec: CurrencyCheckSpec): AlgebraViolation[] => {
  const violations: AlgebraViolation[] = []
  for (const value of spec.values) {
    const res = checkCurrencyValue(value)
    if (!res.ok) {
      violations.push({
        law: "currency-safe",
        name: spec.name,
        message: res.reason ?? "Unsafe currency value.",
        counterexample: String(value),
      })
    }
  }
  for (const [l, op, r] of spec.pairs ?? []) {
    const res = checkCurrencyOperation(l, op, r)
    if (!res.ok) {
      violations.push({
        law: "currency-safe",
        name: spec.name,
        message: res.reason ?? "Unsafe currency arithmetic.",
        counterexample: `${String(l)} ${op} ${String(r)}`,
      })
    }
  }
  return violations
}

/** Aggregate and verify all provided P5 algebraic UI laws. */
export const checkAlgebraLaws = (suite: AlgebraLawSuite): AlgebraLawReport => {
  const violations: AlgebraViolation[] = []
  let checkedLaws = 0
  for (const spec of suite.undoRedo ?? []) {
    checkedLaws += 1
    violations.push(...checkUndoRedoLaw(spec))
  }
  for (const spec of suite.optimistic ?? []) {
    checkedLaws += 1
    violations.push(...checkOptimisticLaw(spec))
  }
  for (const spec of suite.collections ?? []) {
    checkedLaws += 1
    violations.push(...checkCollectionLaw(spec))
  }
  for (const spec of suite.validationSchemas ?? []) {
    checkedLaws += 1
    violations.push(...checkValidationSchemaLaw(spec))
  }
  for (const spec of suite.crdts ?? []) {
    checkedLaws += 1
    violations.push(...checkCrdtMergeLaw(spec))
  }
  for (const spec of suite.currency ?? []) {
    checkedLaws += 1
    violations.push(...checkCurrencySpec(spec))
  }
  return {
    ok: isAlgebraClean(violations.length),
    checkedLaws,
    violations,
  }
}
