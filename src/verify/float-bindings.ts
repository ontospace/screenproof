// Float64 and Boolean constants of a solver model, by name prefix.
import { readSmtModel, smtBoolean, smtFloat64 } from "./smt-output"

/** Concrete bindings only. An unreadable model has none, so the caller's replay cannot succeed from it. */
export const readFloatBindings = (model: string, prefix: string): Map<string, number | boolean> => {
  const map = new Map<string, number | boolean>()
  for (const [name, { value }] of readSmtModel(model) ?? []) {
    const scalar = name.startsWith(prefix) ? (smtBoolean(value) ?? smtFloat64(value)) : undefined
    if (scalar !== undefined) map.set(name.slice(prefix.length), scalar)
  }
  return map
}
