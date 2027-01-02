import { flatMapAsync } from "../../lang/ts/async"
import type { ClassElement, ClassLikeDeclaration } from "../../lang/ts"
import { classAt, hasClassModifier } from "./float-classes"
import type { ExprHost } from "./float-expr"
import type { Callable } from "./float-functions"
import { equalValues, fork, nullish, OBJECT, textValue, type FlowState, type Frame, type Value } from "./float-model"
import { computedKey } from "./float-property-key"
import { literalKey } from "./float-records"
import type { JsPropertyKey } from "./float-symbols"
import { constOf, knownGuard, not } from "./float-terms"

export type KeyDomain = "string" | "symbol" | "unknown"

/** Symbol identity can select a method without a concrete key. Competing
 * slots in the receiver or its prototype must all be disjoint. */
export const symbolicClassMethod = (s: FlowState, recv: Value, key: Value): Callable | undefined => {
  if (recv.kind !== "ref" || key.kind !== "symbol" || constOf(nullish(key)) !== false) return
  const cls = classAt(s, recv)
  const store = s.heap.get(recv.id)
  if (!cls || !store || cls.definition.reason || store.classInvalidated || store.classOpenDispatch) return
  const candidates = cls.definition.unknownKeys.filter(({ role, domain }) => domain !== "string" && (role === cls.role || (role === "prototype" && cls.role === "instance")))
  if (candidates.length !== 1) return
  const [target] = candidates
  if (!target?.value || target.accessor || !target.callable) return
  const same = equalValues(target.value, key)
  if (same === undefined || knownGuard(s.facts, same) !== true) return
  const proto = cls.role === "instance" ? s.heap.get(cls.definition.prototype) : undefined
  if (proto?.classInvalidated) return
  for (const obj of [store, proto]) {
    if (!obj) continue
    if ([...obj.fields.keys(), ...(obj.classMembers?.keys() ?? [])].some((name) => typeof name === "symbol")) return
  }
  return target.callable
}

type ElementKey = { readonly element: ClassElement; readonly name: JsPropertyKey }
type UnknownElementKey = { readonly element: ClassElement; readonly domain: KeyDomain; readonly value?: Value }
type KeyPlan = { state: FlowState; keys: ElementKey[]; unknown: UnknownElementKey[]; thrown?: Value }
export const namesOf = async (host: ExprHost, node: ClassLikeDeclaration, s: FlowState, frame?: Frame) => {
  const { model: m } = host
  const { ts } = m
  let paths: KeyPlan[] = [{ state: s, keys: [], unknown: [] }]
  for (const element of node.members) {
    if (hasClassModifier(m, element, ts.ModifierFlags.Ambient | ts.ModifierFlags.Abstract)) continue
    const name = element.name
    if (!name) continue
    if (!ts.isComputedPropertyName(name)) {
      if (ts.isIdentifier(name) || ts.isPrivateIdentifier(name) || ts.isStringLiteralLike(name) || ts.isNumericLiteral(name)) {
        const key = ts.isNumericLiteral(name) ? String(Number(name.text)) : name.text
        paths = paths.map((p) => ({ ...p, keys: [...p.keys, { element, name: key }] }))
      } else paths = paths.map((p) => ({ ...p, unknown: [...p.unknown, { element, domain: "unknown" }] }))
      continue
    }
    paths = await flatMapAsync(paths, async (p) =>
      p.thrown
        ? [p]
        : (await computedKey(host, name, p.state, frame)).flatMap((r): KeyPlan[] => {
            if (r.thrown) return [{ ...p, state: r.state, thrown: r.value }]
            const key = literalKey(r.value)
            const isStatic = hasClassModifier(m, element, ts.ModifierFlags.Static)
            if (isStatic && key === "prototype") return [{ ...p, state: r.state, thrown: OBJECT }]
            if (key === undefined) {
              const domain: KeyDomain =
                r.value.kind === "symbol" && constOf(nullish(r.value)) === false
                  ? "symbol"
                  : r.value.kind === "string" || r.value.kind === "number" || r.value.kind === "bool"
                    ? "string"
                    : "unknown"
              const open = { ...p, state: r.state, unknown: [...p.unknown, { element, domain, value: r.value }] }
              if (!isStatic || domain === "symbol") return [open]
              const forbidden = equalValues(r.value, textValue("prototype")) ?? m.fresh("static key is prototype", "Bool", false)
              if (constOf(forbidden) === false) return [open]
              if (constOf(forbidden) === true) return [{ ...p, state: r.state, thrown: OBJECT }]
              const failed = fork(r.state, forbidden)
              failed.concrete = false
              const viable = fork(r.state, not(forbidden))
              viable.concrete = false
              return [
                { ...open, state: viable },
                { ...p, state: failed, thrown: OBJECT },
              ]
            }
            return [{ ...p, state: r.state, keys: [...p.keys, { element, name: key }] }]
          })
    )
  }
  return paths
}
