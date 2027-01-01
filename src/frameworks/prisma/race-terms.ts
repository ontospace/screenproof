// Values in Prisma equality predicates are symbolic scalar equivalence classes.
// Distinct literal types stay distinct (for example 1 and "1").
import type { SourceValue } from "../db/source-identity"

export type RaceKey = SourceValue | { readonly kind: "undefined" }
export type KeyObject = ReadonlyMap<string, RaceKey>
export type RaceBool =
  | { readonly kind: "constant"; readonly value: boolean }
  | { readonly kind: "atom"; readonly key: string }
  | { readonly kind: "key-eq"; readonly left: RaceKey; readonly right: RaceKey }
  | { readonly kind: "not"; readonly inner: RaceBool }
  | { readonly kind: "and" | "or"; readonly args: readonly RaceBool[] }

export const bconst = (value: boolean): RaceBool => ({ kind: "constant", value })
export const bnot = (inner: RaceBool): RaceBool => (inner.kind === "constant" ? bconst(!inner.value) : inner.kind === "not" ? inner.inner : { kind: "not", inner })
export const bgroup = (kind: "and" | "or", args: readonly RaceBool[]): RaceBool => {
  const identity = kind === "and"
  if (args.some((x) => x.kind === "constant" && x.value !== identity)) return bconst(!identity)
  const terms = args.flatMap((x) => (x.kind === "constant" ? [] : x.kind === kind ? [...x.args] : [x]))
  return terms.length === 0 ? bconst(identity) : terms.length === 1 ? terms[0]! : { kind, args: terms }
}
export const batom = (key: string): RaceBool => ({ kind: "atom", key })
export const beq = (left: RaceKey, right: RaceKey): RaceBool =>
  left.kind === "literal" && right.kind === "literal"
    ? bconst(left.value === right.value)
    : left.kind === "undefined" || right.kind === "undefined"
      ? bconst(left.kind === right.kind)
      : left.kind !== "literal" && right.kind !== "literal" && left.key === right.key
        ? bconst(true)
        : { kind: "key-eq", left, right }

export type KeyPredicate =
  | { readonly kind: "equal"; readonly field: string; readonly value: RaceKey }
  | { readonly kind: "and" | "or"; readonly args: readonly KeyPredicate[] }
  | { readonly kind: "not"; readonly inner: KeyPredicate }

export interface RaceLookup {
  readonly id: string
  readonly model: string
  readonly where: KeyPredicate
  readonly phase: "before" | "recovery" | "success"
  readonly inTransaction: boolean
}

export interface RacePath {
  readonly test: RaceBool
  readonly attempt: boolean
  readonly outcome: "missing" | "threw" | "returned" | "unhandled"
  readonly returnedLookup?: string
  readonly reads: readonly RaceLookup[]
  readonly create?: KeyObject
  readonly where?: KeyPredicate
  readonly unmodeled?: string
}

export interface RacePlan {
  readonly operation: "create" | "upsert"
  readonly databaseUpsertKey?: string
  readonly success: readonly RacePath[]
  readonly conflict: readonly RacePath[]
  readonly uniqueKeys: readonly (readonly string[])[]
  readonly generatedUniqueFields: readonly string[]
  readonly assumedUniqueKeys: boolean
  readonly transactional: boolean
  readonly serializable: boolean
  readonly abortsOnUniqueError: boolean
  readonly knownConflictShape: boolean
  readonly inputConstraints: readonly RaceBool[]
}
