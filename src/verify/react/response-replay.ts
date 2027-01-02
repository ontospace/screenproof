import { ReactProvider } from "./effect-environment"
import type { ReactResponseScenario } from "./response-scenario"

// JSON alone loses provider behavior, object identity, array holes and
// exceptional numeric values. Store the graph as data, never as host code.
const format = "screenproof/react-response/1"
export const stringifyReactResponseScenario = (scenario: ReactResponseScenario): string => {
  const ids = new Map<object, number>()
  const encode = (input: unknown): unknown => {
    if (input === undefined) return ["undefined"]
    if (typeof input === "bigint") return ["bigint", String(input)]
    if (typeof input === "number" && (!Number.isFinite(input) || Object.is(input, -0))) return ["number", Object.is(input, -0) ? "-0" : String(input)]
    if (input === null || typeof input === "string" || typeof input === "number" || typeof input === "boolean") return input
    if (typeof input !== "object") throw new TypeError("React scenario inputs must be data.")
    const id = ids.get(input)
    if (id !== undefined) return ["ref", id]
    ids.set(input, ids.size)
    if (input instanceof ReactProvider) return ["provider", encode(input.result), encode(input.actions)]
    const entries = Object.entries(input).map(([k, v]) => [k, encode(v)])
    return Array.isArray(input) ? ["array", input.length, entries] : ["record", entries]
  }
  return JSON.stringify([format, encode(scenario)])
}

const invalid = (): never => {
  throw new TypeError("Invalid React response scenario.")
}
export const parseReactResponseScenario = (text: string): ReactResponseScenario => {
  const data: unknown = JSON.parse(text)
  if (!Array.isArray(data) || data.length !== 2 || data[0] !== format) return invalid()
  const objects: object[] = []
  const decode = (encoded: unknown): unknown => {
    if (!Array.isArray(encoded)) return encoded === null || ["string", "number", "boolean"].includes(typeof encoded) ? encoded : invalid()
    const [kind, item, extra] = encoded
    if (kind === "undefined") return undefined
    if (kind === "number" && ["NaN", "-0", "Infinity", "-Infinity"].includes(item)) return Number(item)
    if (kind === "bigint" && typeof item === "string") return BigInt(item)
    if (kind === "ref") return Number.isSafeInteger(item) && item >= 0 && item < objects.length ? objects[item] : invalid()
    if (kind === "provider") {
      const provider = new ReactProvider()
      objects.push(provider)
      Object.defineProperties(provider, { result: { value: decode(item) }, actions: { value: decode(extra) } })
      return provider
    }
    if (kind !== "array" && kind !== "record") return invalid()
    const entries = kind === "array" ? extra : item
    if (!Array.isArray(entries)) return invalid()
    if (kind === "array" && (!Number.isSafeInteger(item) || item < 0 || item > 0xffffffff)) return invalid()
    const value: object = kind === "array" ? Array(item) : {}
    objects.push(value)
    for (const field of entries) {
      if (!Array.isArray(field) || field.length !== 2 || typeof field[0] !== "string" || Object.hasOwn(value, field[0])) return invalid()
      Object.defineProperty(value, field[0], { enumerable: true, configurable: true, writable: true, value: decode(field[1]) })
    }
    return value
  }
  const value = decode(data[1]) as Partial<ReactResponseScenario> | undefined
  if (!value || typeof value.name !== "string" || typeof value.component !== "string" || !Array.isArray(value.imports) || !("props" in value)) return invalid()
  if ((value.event !== undefined) === "nextProps" in value) return invalid()
  return value as ReactResponseScenario
}
