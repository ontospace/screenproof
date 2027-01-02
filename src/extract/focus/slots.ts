import type { Node } from "../../lang/ts"
import { FocusUnsupported, is, native, type ElementValue, type Runtime, type Value, type Values } from "./runtime"

export const singleChild = (item: ElementValue): ElementValue => {
  const children = item.children.filter((child) => child != null && child !== false && !(typeof child === "string" && child.trim() === ""))
  const child = children[0]
  if (children.length !== 1 || !is(child, "element")) throw new FocusUnsupported(item.at, "A dialog slot must identify a single rendered element.")
  return child
}

export const mergeRefs = (...values: readonly Value[]): Value => {
  const refs = values.filter((value) => value != null)
  return refs.length < 2 ? refs[0] : { kind: "refs", values: refs }
}

const combinedHandler = (child: Value, slot: Value, name: string): Value =>
  native(
    async (args, at, runtime) => {
      await runtime.call(child, args, at)
      return await runtime.call(slot, args, at)
    },
    `slot-handler:${name}`,
    [child, slot]
  )

export const slot = (child: ElementValue, props: Values): ElementValue => {
  const attrs = new Map([...props, ...child.attrs])
  if (!child.attrs.has("children")) attrs.delete("children")
  for (const [name, second] of props) {
    const first = child.attrs.get(name)
    if (first == null || second == null) continue
    if (name.startsWith("on")) attrs.set(name, combinedHandler(first, second, name))
    else if (name === "ref") attrs.set(name, mergeRefs(first, second))
    else if (name === "style" && is(first, "record") && is(second, "record")) attrs.set(name, { kind: "record", fields: new Map([...second.fields, ...first.fields]) })
  }
  return { ...child, attrs }
}

export const assignRef = (rt: Runtime, value: Value, id: string, at: Node): void => {
  const callbacks: Value[] = []
  const visit = (value: Value): void => {
    if (is(value, "refs")) {
      value.values.forEach(visit)
      return
    }
    if (is(value, "ref")) {
      const existing = rt.view.bindings.get(value.id)
      if (existing && existing !== id) throw new FocusUnsupported(at, "One focus ref is attached to several mounted elements.")
      rt.view.bindings.set(value.id, id)
    } else if (is(value, "closure") || is(value, "call")) callbacks.push(value)
    else if (value != null) throw new FocusUnsupported(at, "Cannot resolve this element's ref assignment.")
  }
  visit(value)
  if (callbacks.length === 0) return
  const first = callbacks[0]!
  const valueToCall = callbacks.slice(1).reduce((previous, next) => combinedHandler(previous, next, "ref"), first)
  rt.view.refCallbacks.set(id, { value: valueToCall, at })
}
