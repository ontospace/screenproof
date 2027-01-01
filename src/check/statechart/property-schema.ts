import type { TemporalFinding, TemporalProperty } from "./types"

type TemporalKind = TemporalProperty["kind"]

const fields = {
  always: ["tag"],
  af: ["tag"],
  neverTogether: ["tagA", "tagB"],
  agImpliesAf: ["triggerTag", "targetTag"],
  eventuallyAfter: ["triggerTag", "targetTag"],
  strongUntil: ["holdTag", "targetTag"],
  nextMustBe: ["fromTag", "allowedNextTags"],
  forbiddenUntil: ["startTag", "forbiddenTag", "releaseTag"],
} as const satisfies { [K in TemporalKind]: readonly Exclude<keyof Extract<TemporalProperty, { kind: K }>, "id" | "kind">[] }

const record = (value: unknown): Record<string, unknown> | undefined =>
  typeof value === "object" && value !== null && !Array.isArray(value) ? (value as Record<string, unknown>) : undefined

const declaredKind = (value: unknown): TemporalKind | undefined => (typeof value === "string" && Object.hasOwn(fields, value) ? (value as TemporalKind) : undefined)

/** Check the runtime shape also used by the JSON boundary. */
export const validateTemporalProperty = (value: unknown, at: string): string | undefined => {
  const input = record(value)
  if (input === undefined) return `${at} must be an object.`
  if (!Object.hasOwn(input, "id") || typeof input.id !== "string") return `${at}.id must be a string.`
  const kind = Object.hasOwn(input, "kind") ? declaredKind(input.kind) : undefined
  if (kind === undefined) return `${at}.kind must be one of ${Object.keys(fields).join(", ")}.`
  for (const key of fields[kind]) {
    const field = Object.hasOwn(input, key) ? input[key] : undefined
    if (key === "allowedNextTags") {
      if (!Array.isArray(field) || [...field].some((tag) => typeof tag !== "string")) return `${at}.${key} must be an array of strings.`
    } else if (typeof field !== "string") {
      return `${at}.${key} must be a string.`
    }
  }
  return undefined
}

type Request = { readonly property: TemporalProperty } | { readonly failure: TemporalFinding }

const reject = (propertyId: string, kind: TemporalFinding["kind"], message: string): Request => ({
  failure: { propertyId, kind, ok: false, reason: "inconclusive", message },
})

export const temporalRequests = (properties: unknown): Request[] => {
  if (!Array.isArray(properties)) return [reject("properties", "invalid", "properties must be an array.")]
  const counts = new Map<string, number>()
  for (const value of properties) {
    const input = record(value)
    const id = input !== undefined && Object.hasOwn(input, "id") ? input.id : undefined
    if (typeof id === "string") counts.set(id, (counts.get(id) ?? 0) + 1)
  }
  return Array.from(properties, (value, index) => {
    const input = record(value)
    const at = `properties[${index}]`
    const id = typeof input?.id === "string" ? input.id : at
    const shapeError = validateTemporalProperty(value, at)
    const kind = declaredKind(input?.kind) ?? "invalid"
    if (shapeError !== undefined) return reject(id, kind, shapeError)
    if ((counts.get(id) ?? 0) > 1) return reject(id, kind, `Temporal property ID "${id}" is declared more than once.`)
    return { property: value as TemporalProperty }
  })
}
