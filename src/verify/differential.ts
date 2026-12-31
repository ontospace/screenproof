// lemmascript-exempt(io-adapter): Post-bundle differential execution checker comparing source and bundled function outputs.
import type { ProofLevel } from "../receipt"

export interface DifferentialMismatch {
  readonly index: number
  readonly input: readonly unknown[]
  readonly sourceOutcome: { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly error: string }
  readonly bundledOutcome: { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly error: string }
  readonly reason: string
}

export interface DifferentialOptions {
  readonly name?: string
  readonly strictSignedZero?: boolean
  readonly strictUndefinedKeys?: boolean
}

export interface DifferentialReport {
  readonly ok: boolean
  readonly name: string
  readonly proofLevel: ProofLevel
  readonly checkedCount: number
  readonly mismatches: readonly DifferentialMismatch[]
}

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null

const sameValue = (a: unknown, b: unknown, opts: DifferentialOptions, seen: WeakMap<object, object>): { readonly ok: true } | { readonly ok: false; readonly reason: string } => {
  if (typeof a === "number" && typeof b === "number") {
    if (Number.isNaN(a) && Number.isNaN(b)) return { ok: true }
    if (opts.strictSignedZero === true && Object.is(a, b)) return { ok: true }
    if (opts.strictSignedZero !== true && a === b) return { ok: true }
    return { ok: false, reason: `number mismatch: ${String(Object.is(a, -0) ? "-0" : a)} !== ${String(Object.is(b, -0) ? "-0" : b)}` }
  }
  if (Object.is(a, b)) return { ok: true }
  if (typeof a !== typeof b || a === null || b === null) return { ok: false, reason: `type/value mismatch: ${String(a)} !== ${String(b)}` }
  if (!isRecord(a) || !isRecord(b)) return { ok: false, reason: `primitive mismatch: ${String(a)} !== ${String(b)}` }

  const prev = seen.get(a)
  if (prev !== undefined) return prev === b ? { ok: true } : { ok: false, reason: "cyclic structure mismatch" }
  seen.set(a, b)

  if (a instanceof Date || b instanceof Date) {
    if (!(a instanceof Date && b instanceof Date)) return { ok: false, reason: "Date vs non-Date mismatch" }
    return Object.is(a.getTime(), b.getTime()) ? { ok: true } : { ok: false, reason: `Date mismatch: ${a.toISOString()} !== ${b.toISOString()}` }
  }
  if (a instanceof RegExp || b instanceof RegExp) {
    if (!(a instanceof RegExp && b instanceof RegExp)) return { ok: false, reason: "RegExp vs non-RegExp mismatch" }
    return a.source === b.source && a.flags === b.flags ? { ok: true } : { ok: false, reason: `RegExp mismatch: ${String(a)} !== ${String(b)}` }
  }
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b)) return { ok: false, reason: "array vs non-array mismatch" }
    if (a.length !== b.length) return { ok: false, reason: `array length mismatch: ${a.length} !== ${b.length}` }
    for (let i = 0; i < a.length; i += 1) {
      const sub = sameValue(a[i], b[i], opts, seen)
      if (!sub.ok) return { ok: false, reason: `[${i}]: ${sub.reason}` }
    }
    return { ok: true }
  }
  if (a instanceof Map || b instanceof Map) {
    if (!(a instanceof Map && b instanceof Map)) return { ok: false, reason: "Map vs non-Map mismatch" }
    if (a.size !== b.size) return { ok: false, reason: `Map size mismatch: ${a.size} !== ${b.size}` }
    for (const [k, v] of a.entries()) {
      if (!b.has(k)) return { ok: false, reason: `Map missing key ${String(k)}` }
      const sub = sameValue(v, b.get(k), opts, seen)
      if (!sub.ok) return { ok: false, reason: `Map[${String(k)}]: ${sub.reason}` }
    }
    return { ok: true }
  }
  if (a instanceof Set || b instanceof Set) {
    if (!(a instanceof Set && b instanceof Set)) return { ok: false, reason: "Set vs non-Set mismatch" }
    if (a.size !== b.size) return { ok: false, reason: `Set size mismatch: ${a.size} !== ${b.size}` }
    for (const v of a.values()) {
      if (!b.has(v)) return { ok: false, reason: `Set missing value ${String(v)}` }
    }
    return { ok: true }
  }

  const keysA = Object.keys(a).filter((k) => opts.strictUndefinedKeys === true || a[k] !== undefined)
  const keysB = Object.keys(b).filter((k) => opts.strictUndefinedKeys === true || b[k] !== undefined)
  if (keysA.length !== keysB.length) return { ok: false, reason: `object key count mismatch: ${keysA.length} !== ${keysB.length}` }
  for (const k of keysA) {
    if (!Object.hasOwn(b, k)) return { ok: false, reason: `missing object key "${k}"` }
    const sub = sameValue(a[k], b[k], opts, seen)
    if (!sub.ok) return { ok: false, reason: `.${k}: ${sub.reason}` }
  }
  return { ok: true }
}

const invokeSafe = async <TArgs extends readonly unknown[], TResult>(
  fn: (...args: TArgs) => TResult | Promise<TResult>,
  args: TArgs
): Promise<{ readonly ok: true; readonly value: TResult } | { readonly ok: false; readonly error: string }> => {
  try {
    const value = await fn(...args)
    return { ok: true, value }
  } catch (err) {
    return { ok: false, error: err instanceof Error ? `${err.name}: ${err.message}` : String(err) }
  }
}

/**
 * Execute a source function and its bundled counterpart over identical deterministic inputs,
 * flagging any divergence in return values or thrown errors.
 */
export const checkDifferentialExecution = async <TArgs extends readonly unknown[], TResult>(
  sourceFn: (...args: TArgs) => TResult | Promise<TResult>,
  bundledFn: (...args: TArgs) => TResult | Promise<TResult>,
  inputs: readonly TArgs[],
  options: DifferentialOptions = {}
): Promise<DifferentialReport> => {
  const name = options.name ?? (sourceFn.name || "anonymous")
  const mismatches: DifferentialMismatch[] = []

  for (let i = 0; i < inputs.length; i += 1) {
    const args = inputs[i]!
    const sourceOutcome = await invokeSafe(sourceFn, args)
    const bundledOutcome = await invokeSafe(bundledFn, args)
    if (sourceOutcome.ok !== bundledOutcome.ok) {
      mismatches.push({
        index: i,
        input: args,
        sourceOutcome,
        bundledOutcome,
        reason: sourceOutcome.ok ? "source returned value but bundled threw" : "source threw but bundled returned value",
      })
      continue
    }
    if (!sourceOutcome.ok && !bundledOutcome.ok) {
      if (sourceOutcome.error !== bundledOutcome.error) {
        mismatches.push({
          index: i,
          input: args,
          sourceOutcome,
          bundledOutcome,
          reason: `thrown error mismatch: ${sourceOutcome.error} !== ${bundledOutcome.error}`,
        })
      }
      continue
    }
    if (sourceOutcome.ok && bundledOutcome.ok) {
      const cmp = sameValue(sourceOutcome.value, bundledOutcome.value, options, new WeakMap())
      if (!cmp.ok) {
        mismatches.push({
          index: i,
          input: args,
          sourceOutcome,
          bundledOutcome,
          reason: cmp.reason,
        })
      }
    }
  }

  return {
    ok: mismatches.length === 0,
    name,
    proofLevel: "property-checked",
    checkedCount: inputs.length,
    mismatches,
  }
}
