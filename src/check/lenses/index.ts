// lemmascript-exempt(io-adapter): P31 bidirectional edit-lens client storage migration verifier (GetPut, PutGet, PutPut) and offline mutation commutativity checker.
import type { ProofLevel } from "../../receipt"

export interface EditLens<TSource, TView> {
  readonly name: string
  readonly get: (source: TSource) => TView
  readonly put: (source: TSource, view: TView) => TSource
}

export interface LensFinding {
  readonly code: "get-put-violation" | "put-get-violation" | "put-put-violation" | "non-commutative-mutations"
  readonly severity: "error"
  readonly subject: string
  readonly message: string
  readonly counterexample: string
}

export interface LensReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checkedPairs: number
  readonly findings: readonly LensFinding[]
}

/** Portable deep structural equality without Node/Bun utilities. */
export const deepEqual = (a: unknown, b: unknown): boolean => {
  if (Object.is(a, b)) return true
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false
    for (let i = 0; i < a.length; i += 1) {
      if (!deepEqual(a[i], b[i])) return false
    }
    return true
  }
  const recA = a as Record<string, unknown>
  const recB = b as Record<string, unknown>
  const keysA = Object.keys(recA)
  const keysB = Object.keys(recB)
  if (keysA.length !== keysB.length) return false
  for (const k of keysA) {
    if (!Object.prototype.hasOwnProperty.call(recB, k)) return false
    if (!deepEqual(recA[k], recB[k])) return false
  }
  return true
}

const cloneValue = <T>(val: T): T => {
  if (val === null || typeof val !== "object") return val
  if (Array.isArray(val)) return val.map((item) => cloneValue(item)) as unknown as T
  const out: Record<string, unknown> = {}
  for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
    out[k] = cloneValue(v)
  }
  return out as T
}

/**
 * Verify P31 bidirectional edit-lens round-trip laws over supplied source and view states:
 * - GetPut: `put(s, get(s)) == s`
 * - PutGet: `get(put(s, v)) == v`
 * - PutPut (optional): `put(put(s, v1), v2) == put(s, v2)`
 */
export const verifyEditLens = <TSource, TView>(
  lens: EditLens<TSource, TView>,
  sources: readonly TSource[],
  views: readonly TView[],
  opts?: { readonly checkPutPut?: boolean }
): LensReport => {
  const findings: LensFinding[] = []
  let checkedPairs = 0

  // GetPut: ∀s. put(s, get(s)) == s
  for (const s of sources) {
    checkedPairs += 1
    const v = lens.get(cloneValue(s))
    const roundTripped = lens.put(cloneValue(s), cloneValue(v))
    if (!deepEqual(roundTripped, s)) {
      findings.push({
        code: "get-put-violation",
        severity: "error",
        subject: lens.name,
        message: `Lens "${lens.name}" violates GetPut: put(s, get(s)) !== s.`,
        counterexample: JSON.stringify({ source: s, view: v, actual: roundTripped }),
      })
      break
    }
  }

  // PutGet: ∀s, v. get(put(s, v)) == v
  let putGetFailed = false
  for (const s of sources) {
    if (putGetFailed) break
    for (const v of views) {
      checkedPairs += 1
      const updated = lens.put(cloneValue(s), cloneValue(v))
      const readBack = lens.get(cloneValue(updated))
      if (!deepEqual(readBack, v)) {
        findings.push({
          code: "put-get-violation",
          severity: "error",
          subject: lens.name,
          message: `Lens "${lens.name}" violates PutGet: get(put(s, v)) !== v.`,
          counterexample: JSON.stringify({ source: s, view: v, updated, actual: readBack }),
        })
        putGetFailed = true
        break
      }
    }
  }

  // Optional PutPut: ∀s, v1, v2. put(put(s, v1), v2) == put(s, v2)
  if (opts?.checkPutPut === true) {
    let putPutFailed = false
    for (const s of sources) {
      if (putPutFailed) break
      for (const v1 of views) {
        if (putPutFailed) break
        for (const v2 of views) {
          checkedPairs += 1
          const left = lens.put(lens.put(cloneValue(s), cloneValue(v1)), cloneValue(v2))
          const right = lens.put(cloneValue(s), cloneValue(v2))
          if (!deepEqual(left, right)) {
            findings.push({
              code: "put-put-violation",
              severity: "error",
              subject: lens.name,
              message: `Lens "${lens.name}" violates PutPut: put(put(s, v1), v2) !== put(s, v2).`,
              counterexample: JSON.stringify({ source: s, v1, v2, left, right }),
            })
            putPutFailed = true
            break
          }
        }
      }
    }
  }

  return {
    ok: findings.length === 0,
    proofLevel: "property-checked",
    checkedPairs,
    findings,
  }
}

export interface OfflineMutation<TState> {
  readonly id: string
  readonly targetKey?: string
  readonly apply: (state: TState) => TState
}

/**
 * Verify pairwise commutativity of concurrent offline queue mutations:
 * `∀a ≠ b, ∀s. apply(b, apply(a, s)) == apply(a, apply(b, s))`.
 */
export const verifyMutationCommutativity = <TState>(
  mutations: readonly OfflineMutation<TState>[],
  initialStates: readonly TState[]
): LensReport => {
  const findings: LensFinding[] = []
  let checkedPairs = 0

  for (let i = 0; i < mutations.length; i += 1) {
    const a = mutations[i]
    if (a === undefined) continue
    for (let j = i + 1; j < mutations.length; j += 1) {
      const b = mutations[j]
      if (b === undefined) continue
      for (const s of initialStates) {
        checkedPairs += 1
        const ab = b.apply(a.apply(cloneValue(s)))
        const ba = a.apply(b.apply(cloneValue(s)))
        if (!deepEqual(ab, ba)) {
          findings.push({
            code: "non-commutative-mutations",
            severity: "error",
            subject: `${a.id} <> ${b.id}`,
            message: `Offline mutations "${a.id}" and "${b.id}" do not commute.`,
            counterexample: JSON.stringify({ initial: s, ab, ba }),
          })
          break
        }
      }
    }
  }

  return {
    ok: findings.length === 0,
    proofLevel: "property-checked",
    checkedPairs,
    findings,
  }
}
