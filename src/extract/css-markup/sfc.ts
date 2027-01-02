// Lower Vue templates and Svelte markup to markup elements.
import type { AST } from "svelte/compiler"
import type { SFCTemplateBlock } from "@vue/compiler-sfc"
import type { Expression, SourceFile } from "../../lang/ts"
import { componentValues, cssText, splitCss, isSymbol, trimCss } from "../../lang/css/tokens"
import { importedModule } from "./imports"
import { readClasses } from "./classes"
import type { Lowered } from "./jsx"
import { mergeClasses, noClasses, transparent, words, type ClassValue, type Draft } from "./model"
import type { TsModule } from "../../verify/ast-utils"

interface Raw {
  readonly tag: string
  readonly kind: "host" | "component" | "slot"
  readonly line: number
  readonly attributes: Map<string, string | undefined>
  readonly classes: string[]
  readonly expressions: string[]
  readonly events: Set<string>
  readonly children: Raw[]
  spread: boolean
  text: Draft["text"]
}

export interface Component {
  readonly file: string
  readonly scripts: readonly SourceFile[]
  readonly vue?: NonNullable<SFCTemplateBlock["ast"]>
  readonly svelte?: AST.Fragment
  readonly source: string
}

const raw = (tag: string, kind: Raw["kind"], line: number): Raw => ({
  tag,
  kind,
  line,
  attributes: new Map(),
  classes: [],
  expressions: [],
  events: new Set(),
  children: [],
  spread: false,
  text: "none",
})

type VueNode = NonNullable<SFCTemplateBlock["ast"]>["children"][number]
type Open = { file: string; line: number; reason: string }[]
const vueBuiltIns = new Set(["transition", "transition-group", "keep-alive", "teleport", "suspense"])
const kebab = (name: string): string => name.replace(/[A-Z]/g, (letter, at: number) => `${at === 0 ? "" : "-"}${letter.toLowerCase()}`)

/** Node types of @vue/compiler-core: 1 element, 2 text, 5 interpolation. Property types: 6 attribute, 7 directive. */
const readVue = (nodes: readonly VueNode[], parent: Raw | undefined, roots: Raw[], file: string, open: Open): void => {
  for (const node of nodes) {
    if (node.type === 2 && node.content.trim() !== "" && parent !== undefined) parent.text = "always"
    if (node.type === 5 && parent?.text === "none") parent.text = "maybe"
    if (node.type !== 1) continue
    // `<template v-if>` renders only its children.
    if (node.tag === "template") {
      readVue(node.children, parent, roots, file, open)
      continue
    }
    const { line } = node.loc.start
    const item = raw(node.tag, node.tag === "slot" ? "slot" : node.tagType === 1 || vueBuiltIns.has(kebab(node.tag)) ? "component" : "host", line)
    for (const prop of node.props) {
      if (prop.type === 6) {
        if (prop.name === "class") item.classes.push(prop.value?.content ?? "")
        else item.attributes.set(prop.name.toLowerCase(), prop.value?.content ?? "")
        continue
      }
      const argument = prop.arg !== undefined && "content" in prop.arg && "isStatic" in prop.arg && prop.arg.isStatic ? prop.arg.content : undefined
      const expression = prop.exp !== undefined && "content" in prop.exp ? prop.exp.content : undefined
      if (prop.name === "on" && argument !== undefined) item.events.add(argument.toLowerCase())
      if (prop.name === "html") open.push({ file, line, reason: "'v-html' inserts markup" })
      if (prop.name !== "bind") continue
      if (argument === undefined) item.spread = true
      else if (argument === "class") item.expressions.push(expression ?? "undefined")
      else item.attributes.set(argument.toLowerCase(), undefined)
    }
    if (parent === undefined) roots.push(item)
    else parent.children.push(item)
    readVue(node.children, item, roots, file, open)
  }
}

const template = (parts: readonly string[], texts: readonly string[]): string =>
  `\`${texts.map((text, index) => `${text.replace(/[\\`$]/g, String.raw`\$&`)}${index < parts.length ? `\${${parts[index]}}` : ""}`).join("")}\``

const readSvelte = (fragment: AST.Fragment, parent: Raw | undefined, roots: Raw[], component: Component, open: Open): void => {
  const { file, source } = component
  const textOf = (node: object): string => {
    const { start, end } = node as { readonly start: number; readonly end: number }
    return source.slice(start, end)
  }
  const lineAt = (offset: number): number => source.slice(0, offset).split("\n").length
  const inside = (next: AST.Fragment | null | undefined, at = parent): void => {
    if (next) readSvelte(next, at, roots, component, open)
  }
  for (const node of fragment.nodes) {
    switch (node.type) {
      case "Text":
        if (node.data.trim() !== "" && parent !== undefined) parent.text = "always"
        continue
      case "ExpressionTag":
        if (parent?.text === "none") parent.text = "maybe"
        continue
      case "HtmlTag":
        open.push({ file, line: lineAt(node.start), reason: "'{@html}' inserts markup" })
        continue
      case "IfBlock":
        inside(node.consequent)
        inside(node.alternate)
        continue
      case "EachBlock":
        inside(node.body)
        inside(node.fallback)
        continue
      case "AwaitBlock":
        inside(node.pending)
        inside(node.then)
        inside(node.catch)
        continue
      case "KeyBlock":
        inside(node.fragment)
        continue
      case "SnippetBlock": {
        // The component that renders the snippet decides its place.
        const holder = raw("snippet", "component", lineAt(node.start))
        roots.push(holder)
        inside(node.body, holder)
        continue
      }
      case "RenderTag": {
        const item = raw("slot", "slot", lineAt(node.start))
        if (parent === undefined) roots.push(item)
        else parent.children.push(item)
        continue
      }
      default:
    }
    if (!("attributes" in node) || !("fragment" in node)) continue
    if (["SvelteHead", "SvelteOptions", "SvelteWindow", "SvelteDocument", "SvelteBody"].includes(node.type)) continue
    const kind = node.type === "RegularElement" ? "host" : node.type === "SlotElement" ? "slot" : "component"
    const item = raw(node.name, kind, lineAt(node.start))
    for (const attribute of node.attributes) {
      if (attribute.type === "SpreadAttribute") item.spread = true
      if (attribute.type === "OnDirective") item.events.add(attribute.name.toLowerCase())
      if (attribute.type === "ClassDirective") item.expressions.push(`{ ${JSON.stringify(attribute.name)}: ${textOf(attribute.expression)} }`)
      if (attribute.type === "StyleDirective") item.attributes.set("style", undefined)
      if (attribute.type !== "Attribute") continue
      const name = attribute.name.toLowerCase()
      const parts = attribute.value === true ? [] : Array.isArray(attribute.value) ? attribute.value : [attribute.value]
      const literal = parts.every((part) => part.type === "Text") ? parts.map((part) => (part.type === "Text" ? part.data : "")).join("") : undefined
      if (name.startsWith("on")) item.events.add(name.slice(2))
      if (name !== "class") item.attributes.set(name, literal)
      else if (literal !== undefined) item.classes.push(literal)
      else if (parts.length === 1 && parts[0]!.type === "ExpressionTag") item.expressions.push(textOf(parts[0]!.expression))
      else {
        const texts = [""]
        const values: string[] = []
        for (const part of parts) {
          if (part.type === "Text") texts[texts.length - 1] += part.data
          else {
            values.push(textOf(part.expression))
            texts.push("")
          }
        }
        item.expressions.push(template(values, texts))
      }
    }
    if (parent === undefined) roots.push(item)
    else parent.children.push(item)
    inside(node.fragment, item)
  }
}

/** The declarations of a static style attribute. */
const inlineStyle = (text: string | undefined): ReadonlyMap<string, string> | undefined => {
  const tokens = componentValues(text ?? "")
  if (tokens === undefined) return undefined
  const out = new Map<string, string>()
  for (const part of splitCss(tokens, (token) => isSymbol(token, ";"))) {
    const [name, colon, ...value] = trimCss(part)
    if (name === undefined) continue
    if (name.kind !== "ident" || !isSymbol(colon, ":")) return undefined
    out.set(name.value.startsWith("--") ? name.value : name.value.toLowerCase(), cssText(trimCss(value)))
  }
  return out
}

/** Lower one component. `resolve` gives the component file of an import. */
export const lowerComponent = async (ts: TsModule, component: Component, resolve: (from: string, specifier: string) => string | undefined): Promise<Lowered> => {
  const { file } = component
  const open: Open = []
  const roots: Raw[] = []
  if (component.vue !== undefined) readVue(component.vue.children, undefined, roots, file, open)
  if (component.svelte !== undefined) readSvelte(component.svelte, undefined, roots, component, open)
  const all: Raw[] = []
  const list = (items: readonly Raw[]): void => {
    for (const item of items) {
      all.push(item)
      list(item.children)
    }
  }
  list(roots)
  const codes = [...new Set(all.flatMap(({ expressions }) => expressions))]
  const parsed = await ts.parseSources(codes.map((code, index) => ({ path: `/class-${index}.ts`, code: `(${code})` })))
  const expressions = new Map<string, Expression>()
  for (const [index, code] of codes.entries()) {
    const statement = parsed.get(`/class-${index}.ts`)?.statements[0]
    if (statement !== undefined && ts.isExpressionStatement(statement)) expressions.set(code, statement.expression)
  }
  const reader = { ts, scope: file, moduleOf: () => Promise.resolve(undefined), memberOf: () => Promise.resolve(undefined) }
  const elements: Draft[] = []
  const slots: { owner: string; slot: Draft }[] = []
  const build = async (item: Raw, parent: Draft | undefined): Promise<void> => {
    const at = { file, line: item.line }
    const values: ClassValue[] = item.classes.map((text) => ({ parts: [{ when: { kind: "true" }, names: words(text) }] }))
    for (const code of item.expressions) {
      const expression = expressions.get(code)
      values.push(expression === undefined ? { parts: [], open: `the class expression '${code.slice(0, 60)}' does not parse` } : await readClasses(reader, expression))
    }
    // Vue adds the class of a component tag to the root element of the component. Svelte spreads the props.
    if (parent === undefined || item.spread) values.push({ parts: [], forwards: true })
    let target: string | undefined
    if (item.kind === "component") {
      const specifier = importedModule(ts, component.scripts, item.tag)
      const path = specifier === undefined ? undefined : resolve(file, specifier)
      target = component.vue !== undefined && vueBuiltIns.has(kebab(item.tag)) ? transparent : path
      if (target === undefined && item.tag !== "snippet") open.push({ ...at, reason: `the component '${item.tag}' has no source in the project` })
    }
    const dynamic = item.attributes.has("style") && item.attributes.get("style") === undefined
    const inline = dynamic || item.spread ? undefined : inlineStyle(item.attributes.get("style"))
    const element: Draft = {
      ...at,
      tag: item.tag,
      kind: item.kind,
      ...(target === undefined ? {} : { target }),
      owner: item.tag === "snippet" || parent?.owner.endsWith("snippet") ? `${file}:${item.line} snippet` : file,
      classes: values.length === 0 ? noClasses : mergeClasses(values),
      attributes: item.attributes,
      spread: item.spread,
      events: item.events,
      ...(inline === undefined ? {} : { inline }),
      ...(parent === undefined ? {} : { parent }),
      children: [],
      text: item.text,
    }
    parent?.children.push(element)
    elements.push(element)
    if (item.kind === "slot") slots.push({ owner: file, slot: element })
    for (const child of item.children) await build(child, element)
  }
  for (const item of roots) await build(item, undefined)
  return { elements, slots, open }
}
