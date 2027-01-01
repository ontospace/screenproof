import type { Mounted, MountResult } from "./mount"
import type { Branch, Site } from "./render-ir"
import type { Term } from "./terms"

// These are the parser stack transitions and structural list policies this model
// checks. Real HTML parsing includes insertion modes not represented here.
const P_CLOSERS = new Set(
  "address article aside blockquote details dialog div dl fieldset figcaption figure footer form h1 h2 h3 h4 h5 h6 header hgroup hr main menu nav ol p pre search section table ul li dt dd xmp listing plaintext".split(
    " "
  )
)
const LI_CONTAINERS = new Set(["ul", "ol", "menu"])
const SCOPE_BOUNDARY = new Set(["html", "table", "td", "th", "template", "applet", "marquee", "object"])

export interface NestingEdge {
  readonly conditions: readonly Term[]
  readonly site: Site
  readonly description: string
  readonly trace: string
}

const inScope = (stack: readonly string[], tag: string): boolean => {
  for (let i = stack.length - 1; i >= 0; i--) {
    const open = stack[i]!
    if (open === tag) return true
    if (SCOPE_BOUNDARY.has(open)) return false
  }
  return false
}

export const nestingEdges = (render: Branch<MountResult>): NestingEdge[] => {
  const edges: NestingEdge[] = []
  const walk = (nodes: readonly Mounted[], stack: readonly string[], conditions: readonly Term[]): void => {
    for (const node of nodes) {
      if (node.kind === "repeat") {
        for (const variant of node.cases) walk(variant.value.nodes, stack, [...conditions, ...variant.state.guards])
        continue
      }
      if (node.kind !== "host") continue
      const tag = node.tag
      const parent = stack.at(-1)
      const push = (description: string, action: string): void => {
        edges.push({ conditions, site: node.site, description, trace: `[${stack.join(" > ")}] + <${tag}> → ${action}` })
      }
      if (P_CLOSERS.has(tag) && inScope(stack, "p")) push(`<${tag}> closes an open <p> during HTML parsing.`, "pop through <p>, then insert the start tag")
      if (parent === "table" && ["tr", "td", "th"].includes(tag)) {
        push(`<${tag}> inside <table> causes the browser to insert a row group.`, "insert <tbody>, then reprocess the start tag")
      }
      if (tag === "a" && stack.includes("a")) push("Nested <a> elements change the document structure during HTML parsing.", "close the earlier active <a>")
      if (tag === "button" && inScope(stack, "button")) push("Nested <button> elements change the document structure during HTML parsing.", "pop through the earlier <button>")
      if (tag === "li" && parent !== undefined && !LI_CONTAINERS.has(parent)) {
        push(`<li> needs a <ul>, <ol>, or <menu> parent in the rendered tree, found <${parent}>.`, "rendered list structure violates the <li> parent policy")
      }
      walk(node.children, [...stack, tag], conditions)
    }
  }
  walk(render.value.nodes, [], render.state.guards)
  return edges
}
