import { flatMapAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import type { Execution } from "./execute"
import { representative } from "./arrays"
import {
  allocate,
  branch,
  cap,
  isMissing,
  select,
  sourceSite,
  UNDEFINED,
  type Branch,
  type Collection,
  type RenderIssue,
  type RenderState,
  type Site,
  type Value,
} from "./render-ir"
import { arrayItems, conditionOf, jsString, materialize, objectFields } from "./render-values"
import { and, equal, FALSE, integerGreater, literal, not, textEqual, TRUE, type Scalar, type Term } from "./terms"

export interface MountedAttr {
  readonly name: string
  readonly present: Term
  readonly value: Term
}

export type Mounted =
  | { readonly kind: "text"; readonly value: Term; readonly site: Site }
  | {
      readonly kind: "host"
      readonly tag: string
      readonly attrs: readonly MountedAttr[]
      readonly attrIssues: readonly RenderIssue[]
      readonly suppress: Term
      readonly children: readonly Mounted[]
      readonly site: Site
    }
  | {
      readonly kind: "repeat"
      readonly source: Extract<Collection, { tag: "input-array" }>
      readonly cases: readonly Branch<MountResult>[]
      readonly loc: Site
      readonly index: Term
      readonly indexUsed: boolean
    }
  | { readonly kind: "opaque" | "fault"; readonly site: Site; readonly reason: string; readonly external?: string }

export interface MountedIdentity {
  readonly kind: "memo" | "provider"
  readonly id: string
  readonly path: string
  readonly site: Site
  readonly name: string
  readonly key: Value
  readonly props: ReadonlyMap<string, Value>
  readonly compare?: Value
}

export interface MountResult {
  readonly nodes: readonly Mounted[]
  readonly identities: readonly MountedIdentity[]
}

const EMPTY: MountResult = { nodes: [], identities: [] }
const result = (state: RenderState, nodes: readonly Mounted[]): Branch<MountResult> => branch(state, { nodes, identities: [] })

const BOOLEAN_ATTRS = new Set(
  "allowFullScreen async autoFocus autoPlay controls default defer disabled disablePictureInPicture disableRemotePlayback formNoValidate hidden inert loop noModule noValidate open playsInline readOnly required reversed scoped seamless itemScope multiple muted selected checked capture download".split(
    " "
  )
)
const OVERLOADED = new Set(["capture", "download"])
const BOOLEAN_STRING = new Set(["contentEditable", "draggable", "spellCheck", "value"])
const OMITTED = new Set(["key", "ref", "children", "dangerouslySetInnerHTML", "suppressHydrationWarning", "suppressContentEditableWarning", "innerHTML"])
const VOID = new Set("area base br col embed hr img input keygen link meta param source track wbr".split(" "))
const URL_ATTRS = new Set(["src", "href", "xlinkHref", "formAction", "action"])
const DOM_NAMES = new Map([
  ["className", "class"],
  ["htmlFor", "for"],
  ["tabIndex", "tabindex"],
  ["defaultChecked", "checked"],
  ["defaultValue", "value"],
])
const VALID_DOM_ATTR = /^[A-Za-z_:][A-Za-z0-9_:.-]*$/
const UNITLESS_STYLE = new Set(
  "animationIterationCount aspectRatio borderImageOutset borderImageSlice borderImageWidth boxFlex boxFlexGroup boxOrdinalGroup columnCount columns flex flexGrow flexPositive flexShrink flexNegative flexOrder gridArea gridRow gridRowEnd gridRowSpan gridRowStart gridColumn gridColumnEnd gridColumnSpan gridColumnStart fontWeight lineClamp lineHeight opacity order orphans scale tabSize widows zIndex zoom fillOpacity floodOpacity stopOpacity strokeDasharray strokeDashoffset strokeMiterlimit strokeOpacity strokeWidth".split(
    " "
  )
)

const attrValue = (state: RenderState, name: string, value: Value, node: Node): readonly MountedAttr[] | RenderIssue => {
  if (isMissing(value)) return []
  const unsupported = (reason: string) => ({ site: sourceSite(node), reason })
  if (name === "style") {
    if (value.tag !== "object" || value.input) return unsupported("Inline style needs a known record of CSS properties.")
    const attrs: MountedAttr[] = []
    for (const [property, entry] of objectFields(state, value)) {
      if (isMissing(entry) || (entry.tag === "scalar" && entry.term.sort === "Bool")) continue
      const text = jsString(entry)
      if (!text) return unsupported(`Style property ${property} cannot be serialized.`)
      const numeric = entry.tag === "scalar" && entry.term.sort === "Float64" ? entry.term : undefined
      const serialized =
        numeric && !property.startsWith("--") && !UNITLESS_STYLE.has(property)
          ? ({ kind: "operation", sort: "String", code: "uf_css_px", args: [numeric], evaluate: (v: Scalar) => (v === 0 ? "0" : String(v) + "px") } as const)
          : ({ kind: "operation", sort: "String", code: "uf_string_trim", args: [text], evaluate: (v: Scalar) => (v as string).trim() } as const)
      attrs.push({ name: `style.${property}`, present: not(equal(serialized, literal(""))), value: serialized })
    }
    return attrs
  }
  if (BOOLEAN_ATTRS.has(name)) {
    if (OVERLOADED.has(name)) {
      if (value.tag === "scalar" && value.term.sort === "Bool") return [{ name, present: value.term, value: literal("") }]
      const text = jsString(value)
      return text ? [{ name, present: TRUE, value: text }] : unsupported(`Cannot serialize optional attribute ${name}.`)
    }
    const present = conditionOf(value)
    return present ? [{ name, present, value: literal("") }] : unsupported(`Cannot determine presence of attribute ${name}.`)
  }
  if (value.tag === "function" || value.tag === "builtin") return []
  if (value.tag === "scalar" && value.term.sort === "Bool" && !BOOLEAN_STRING.has(name) && !name.startsWith("data-") && !name.startsWith("aria-")) return []
  const text = jsString(value)
  if (!text) return unsupported(`Cannot serialize host attribute ${name}.`)
  if (URL_ATTRS.has(name)) {
    const sanitize = (value: Scalar): string => {
      const input = value as string
      let start = 0
      while (start < input.length && input.charCodeAt(start) <= 32) start++
      const scheme = input
        .slice(start)
        .replace(/[\r\n\t]/g, "")
        .toLowerCase()
      return scheme.startsWith("javascript:") ? "javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')" : input
    }
    const sanitized: Term = {
      kind: "operation",
      sort: "String",
      code: "uf_sanitize_url",
      args: [text],
      evaluate: sanitize,
    }
    const present = name === "src" || name === "href" ? not(equal(text, literal(""))) : TRUE
    return [{ name, present, value: sanitized }]
  }
  return [{ name, present: TRUE, value: text }]
}

const hostAttrs = (state: RenderState, props: ReadonlyMap<string, Value>, node: Node): { attrs: MountedAttr[]; issues: RenderIssue[] } => {
  const attrs = new Map<string, MountedAttr>()
  const issues: RenderIssue[] = []
  for (const [name, value] of props) {
    if (OMITTED.has(name) || /^on/i.test(name) || !VALID_DOM_ATTR.test(name)) continue
    const result = attrValue(state, DOM_NAMES.get(name) ?? name, value, node)
    if ("reason" in result) issues.push(result)
    else for (const attr of result) attrs.set(attr.name, attr)
  }
  return { attrs: [...attrs.values()], issues }
}

const host = async (ex: Execution, state: RenderState, element: Extract<Value, { tag: "element" }>, tag: string, path: string, depth: number): Promise<Branch<MountResult>[]> => {
  const { props, node, site } = element
  const children = props.get("children") ?? UNDEFINED
  const silence = props.get("suppressHydrationWarning")
  const suppress = silence?.tag === "scalar" && silence.term.sort === "Bool" ? silence.term : FALSE
  const markup = props.get("dangerouslySetInnerHTML")
  const attributes = hostAttrs(state, props, node)
  if (markup && !isMissing(markup)) {
    const reason = "dangerouslySetInnerHTML needs an HTML parser and DOM model."
    return [result(state, [{ kind: "host", tag, attrs: attributes.attrs, attrIssues: attributes.issues, suppress, site, children: [{ kind: "opaque", site, reason }] }])]
  }
  if (VOID.has(tag) && !isMissing(children)) {
    return [result(state, [{ kind: "fault", site, reason: `<${tag}> is a void element and cannot render children.` }])]
  }
  if (["style", "script", "textarea", "select", "noscript", "template"].includes(tag)) {
    const reason = `<${tag}> has special HTML parse or controlled-value semantics outside this hydration model.`
    if (ex.ctx.purpose === "hydration") return [result(state, [{ kind: "opaque", site, reason }])]
  }
  return (await mount(ex, state, children, node, path + `/${tag}`, depth + 1)).map((mounted) =>
    branch(mounted.state, {
      ...mounted.value,
      nodes: [{ kind: "host", tag, attrs: attributes.attrs, attrIssues: attributes.issues, suppress, children: mounted.value.nodes, site }],
    })
  )
}

const component = async (
  ex: Execution,
  state: RenderState,
  element: Extract<Value, { tag: "element" }>,
  target: Value,
  path: string,
  depth: number
): Promise<Branch<MountResult>[]> => {
  const { node, site, props } = element
  const key = props.get("key") ?? UNDEFINED
  if (target.tag === "builtin" && (target.name === "react.Fragment" || target.name === "react.StrictMode" || target.name === "react.Suspense")) {
    return await mount(ex, state, props.get("children") ?? UNDEFINED, node, path + "/fragment", depth + 1)
  }
  if (target.tag === "provider" || target.tag === "context") {
    const context = target.tag === "provider" ? target.context : target
    const scope = ex.withContext(new Map(ex.ctx.contextValues).set(context.ref, props.get("value") ?? UNDEFINED))
    const mounted = await mount(scope, state, props.get("children") ?? UNDEFINED, node, path + `/provider:${context.ref}`, depth + 1)
    const identity: MountedIdentity = { kind: "provider", id: context.ref, path, site, key, props, name: "React context provider" }
    return mounted.map((r) => branch(r.state, { ...r.value, identities: [identity, ...r.value.identities] }))
  }
  if (target.tag === "memo") {
    const underlying = target.component
    const name = underlying.tag === "function" && underlying.declaration.name ? underlying.declaration.name.getText() : "memoized component"
    const identity: MountedIdentity = {
      kind: "memo",
      id: target.ref,
      path,
      site,
      key,
      props: new Map([...props].filter(([name]) => name !== "key")),
      name,
      ...(target.compare ? { compare: target.compare } : {}),
    }
    return (await component(ex, state, element, underlying, path + `/memo:${target.ref}`, depth + 1)).map((r) =>
      branch(r.state, { ...r.value, identities: [identity, ...r.value.identities] })
    )
  }
  if (target.tag !== "function") {
    return [result(state, [{ kind: "opaque", site, reason: "Cannot resolve the mounted child component.", external: target.tag === "builtin" ? target.name : undefined }])]
  }
  const identity = allocate(ex.ctx, state, node)
  const passed: Value = { tag: "object", ref: identity.value, fields: new Map([...props].filter(([name]) => name !== "key")) }
  return await flatMapAsync(
    await ex.invoke(identity.state, target, [passed], node),
    async (rendered) => await mount(ex, rendered.state, rendered.value, target.declaration, path + `/component:${sourceSite(target.declaration).key}`, depth + 1)
  )
}

const repeated = async (
  ex: Execution,
  state: RenderState,
  value: Extract<Collection, { tag: "input-array" | "mapped-array" }>,
  at: Node,
  path: string,
  depth: number
): Promise<Branch<MountResult>[]> => {
  const source = value.tag === "mapped-array" ? value.source : value
  const index = value.tag === "mapped-array" ? value.index : ex.ctx.terms.variable("Int", `${source.origin}:raw-index`, { range: [0, 0xfffffffe] })
  const inside = and(integerGreater(source.length, index))
  const base = { ...state, guards: [inside] }
  const outputs = value.tag === "mapped-array" ? value.alternatives : await representative(ex, source, index, base, at)
  const candidates = cap(
    ex.ctx,
    at,
    await flatMapAsync(outputs, async (output) => {
      if (source.length.kind === "constant" && source.length.value === 0n) return []
      return await mount(
        ex,
        {
          ...output.state,
          guards: [inside, ...output.state.guards],
          slots: new Map([...output.state.slots, ...state.slots]),
          writes: new Map([...output.state.writes, ...state.writes]),
        },
        output.value,
        at,
        path + "/*",
        depth + 1
      )
    })
  )
  return [
    result(state, [
      {
        kind: "repeat",
        source,
        cases: candidates,
        index,
        indexUsed: value.tag === "mapped-array" && value.indexUsed,
        loc: value.tag === "mapped-array" ? value.site : sourceSite(at),
      },
    ]),
  ]
}

export const mount = async (ex: Execution, state: RenderState, value: Value, at: Node, path = "", depth = 0): Promise<Branch<MountResult>[]> => {
  const site = sourceSite(at)
  if (depth > 48) return [result(state, [{ kind: "opaque", site, reason: "Component nesting exceeds the render expansion limit." }])]
  if (value.tag === "undefined" || value.tag === "null") return [branch(state, EMPTY)]
  if (value.tag === "input")
    return await flatMapAsync(await materialize(ex.ctx, state, value, at), async (formed) => await mount(ex, formed.state, formed.value, at, path, depth + 1))
  if (value.tag === "opaque") return [result(state, [{ kind: "opaque", site: value.issue.site, reason: value.issue.reason }])]
  if (value.tag === "assumed-external") {
    return [result(state, [{ kind: "opaque", site: value.site, reason: `Rendered value of external call ${value.label} is unresolved.`, external: value.label }])]
  }
  if (value.tag === "error") return [result(state, [{ kind: "fault", site: value.site, reason: value.message }])]
  if (value.tag === "scalar") {
    if (value.term.sort === "Bool") return [branch(state, EMPTY)]
    const rendered = jsString(value)
    if (!rendered) return [result(state, [{ kind: "opaque", site, reason: "Cannot serialize this React text child." }])]
    // React treats an empty string as absent. Distinguish it before comparing sibling positions.
    return await select(
      state,
      textEqual(rendered, literal("")),
      async (empty) => [branch(empty, EMPTY)],
      async (visible) => [result(visible, [{ kind: "text", value: rendered, site }])]
    )
  }
  if (value.tag === "element") {
    return typeof value.target === "string" ? await host(ex, state, value, value.target, path, depth) : await component(ex, state, value, value.target, path, depth)
  }
  if (value.tag === "array") {
    let children: Branch<MountResult>[] = [branch(state, EMPTY)]
    for (const [i, child] of arrayItems(state, value).entries()) {
      if (child === undefined) continue
      children = cap(
        ex.ctx,
        at,
        await flatMapAsync(children, async (prior) =>
          (await mount(ex, prior.state, child, at, path + `/${i}`, depth + 1)).map((next) =>
            branch(next.state, { nodes: [...prior.value.nodes, ...next.value.nodes], identities: [...prior.value.identities, ...next.value.identities] })
          )
        )
      )
    }
    return children
  }
  if (value.tag === "input-array" || value.tag === "mapped-array") return await repeated(ex, state, value, at, path, depth)
  if (value.tag === "function" || (value.tag === "builtin" && !value.name.startsWith("browser.") && !value.name.startsWith("external:"))) {
    return [branch(state, EMPTY)]
  }
  return [result(state, [{ kind: "opaque", site, reason: "Child value is outside the React DOM child model." }])]
}
