import { FocusUnsupported, is, isArray, siteOf, type Environment, type Value } from "./runtime"
import type { Snapshot } from "./commit"

/** Preserve the identity relations among retained refs, values, handlers and effect closures. */
export const snapshotKey = (snapshot: Snapshot): string => {
  const objects = new Map<object, number>()
  let count = 0
  const reference = (value: object, fields: () => unknown): unknown => {
    const old = objects.get(value)
    if (old !== undefined) return ["reference", old]
    if (++count > 5000) throw new FocusUnsupported(undefined, "The retained focus environment exceeds 5,000 values.")
    objects.set(value, count)
    return fields()
  }
  const scope = (env: Environment): unknown =>
    reference(env, () => [
      env.instance,
      [...env.values].map(([key, value]) => {
        const declaration = key.valueDeclaration ?? key.declarations?.[0]
        return [declaration ? siteOf(declaration).id : key.name, encode(value)]
      }),
      env.parent ? scope(env.parent) : null,
    ])
  const encode = (value: Value): unknown => {
    if (value === undefined) return ["undefined"]
    if (typeof value === "number" && !Number.isFinite(value)) return ["number", String(value)]
    if (typeof value === "number" && Object.is(value, -0)) return ["number", "-0"]
    if (value === null || typeof value !== "object") return value
    if (isArray(value)) return reference(value, () => ["array", value.map(encode)])
    if (is(value, "closure")) return reference(value, () => ["closure", siteOf(value.fn).id, value.forwardRef ?? false, scope(value.env)])
    if (is(value, "record")) return reference(value, () => ["record", [...value.fields].map(([key, field]) => [key, encode(field)])])
    if (is(value, "element"))
      return reference(value, () => ["element", siteOf(value.at).id, encode(value.tag), [...value.attrs].map(([key, field]) => [key, encode(field)]), value.children.map(encode)])
    if (is(value, "call")) {
      if (!value.signature) throw new FocusUnsupported(undefined, "A retained browser callback has an unsupported identity.")
      return ["callback", value.signature, value.captures?.map(encode)]
    }
    if (is(value, "refs")) return ["refs", value.values.map(encode)]
    if (is(value, "event")) throw new FocusUnsupported(undefined, "A focus handler retains a mutable event across interactions.")
    return value
  }
  const { state, view } = snapshot
  return JSON.stringify([
    state.focus,
    [...state.hooks].sort(([left], [right]) => left.localeCompare(right)).map(([id, value]) => [id, encode(value)]),
    [...state.refs].sort(([left], [right]) => left.localeCompare(right)).map(([id, value]) => [id, encode(value)]),
    [...state.dialogs],
    [...state.closedDialogs],
    [...state.checked],
    [...state.openers],
    state.activation,
    [...snapshot.cleanups].map(([id, value]) => [id, encode(value)]),
    snapshot.listeners.map((item) => [item.target, item.event, item.capture, encode(item.callback)]),
    [...snapshot.memos].map(([id, item]) => [id, item.deps.map(encode), encode(item.value)]),
    [...view.effects].map(([id, effect]) => [id, effect.deps?.map(encode)]),
    [...snapshot.globals].map(([sym, value]) => {
      const declaration = sym.valueDeclaration ?? sym.declarations?.[0]
      return [declaration ? siteOf(declaration).id : sym.name, encode(value)]
    }),
  ])
}
