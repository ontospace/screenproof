// Decode data before it reaches a checker. These predicates only establish the input shape.
// Reachability, ordering, arithmetic, uniqueness and other obligations belong to the engines.
export type Check = (input: unknown, at: string) => string | undefined
export type Fields = Readonly<Record<string, Check>>
export const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)
export const str: Check = (v, at) => (typeof v === "string" ? undefined : at + " must be a string")
export const num: Check = (v, at) => (typeof v === "number" && Number.isFinite(v) ? undefined : at + " must be a finite number")
export const bool: Check = (v, at) => (typeof v === "boolean" ? undefined : at + " must be a boolean")
export const enumOf =
  (...names: string[]): Check =>
  (v, at) =>
    typeof v === "string" && names.includes(v) ? undefined : at + " must be one of " + names.join(", ")
export const either =
  (left: Check, right: Check): Check =>
  (v, at) =>
    left(v, at) === undefined ? undefined : right(v, at)

export const arrayOf =
  (item: Check, min = 0): Check =>
  (v, at) => {
    if (!Array.isArray(v) || v.length < min) return at + (min === 0 ? " must be an array" : " must be a non-empty array")
    for (let i = 0; i < v.length; i += 1) {
      const error = item(v[i], at + "[" + i + "]")
      if (error) return error
    }
    return undefined
  }
export const strings = arrayOf(str)

export const recordOf =
  (item: Check): Check =>
  (v, at) => {
    if (!isRecord(v)) return at + " must be an object"
    for (const [key, value] of Object.entries(v)) {
      const error = item(value, at + "." + key)
      if (error) return error
    }
    return undefined
  }

export const object =
  (fields: Fields): Check =>
  (v, at) => {
    if (!isRecord(v)) return at + " must be an object"
    for (const [name, check] of Object.entries(fields)) {
      const optional = name.endsWith("?")
      const key = optional ? name.slice(0, -1) : name
      if (!Object.hasOwn(v, key)) {
        if (optional) continue
        return at + "." + key + " is required"
      }
      const error = check(v[key], at + "." + key)
      if (error) return error
    }
    return undefined
  }

export const variant =
  (variants: Readonly<Record<string, Fields>>, shared: Fields = {}): Check =>
  (v, at) => {
    if (!isRecord(v) || typeof v.kind !== "string" || !Object.hasOwn(variants, v.kind)) return at + ".kind must be one of " + Object.keys(variants).join(", ")
    return object({ ...shared, ...variants[v.kind] })(v, at)
  }

export interface Schema {
  readonly recognizes: (v: unknown) => boolean
  readonly validate: Check
}

export const model = (fields: Fields, extra?: Check): Schema => {
  const names = Object.keys(fields).map((name) => name.replace(/\?$/, ""))
  const check = object(fields)
  const recognizes = (v: unknown): boolean => isRecord(v) && names.some((name) => Object.hasOwn(v, name))
  return {
    recognizes,
    validate: (v, at) => check(v, at) ?? (!recognizes(v) ? at + " needs a declared model field" : extra?.(v, at)),
  }
}
