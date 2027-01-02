import type * as TypeScript from "../../lang/ts"
import { readMember, readName } from "./bindings"
import { evaluate, propertyEntries } from "./expressions"
import { chain, done, fresh, gap, literal, sequence, UNDEFINED, type Element, type Frame, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { concrete } from "./values"

type Jsx = TypeScript.JsxElement | TypeScript.JsxSelfClosingElement | TypeScript.JsxFragment

const jsxTag = async (rt: Runtime, s: RunState, f: Frame, tag: TypeScript.JsxTagNameExpression): Promise<Value | undefined> => {
  const { ts } = rt.program
  if (ts.isIdentifier(tag)) {
    if (/^[a-z]/.test(tag.text) || tag.text.includes("-")) return literal(tag.text)
    return await readName(rt, s, f, tag)
  }
  if (ts.isPropertyAccessExpression(tag) && ts.isIdentifier(tag.expression)) return await readMember(rt, s, await readName(rt, s, f, tag.expression), tag.name.text, tag)
  return undefined
}

// JSX indentation between lines is not a child. Explicit JSX expressions,
// including a space or undefined, are genuine positions in the child array.
const jsxText = (raw: string): string => {
  const lines = raw.split(/\r\n|\r|\n/)
  const parts = lines.map((line, i) => {
    let text = line.replace(/\t/g, " ")
    if (i > 0) text = text.replace(/^ +/, "")
    if (i < lines.length - 1) text = text.replace(/ +$/, "")
    return text
  })
  return decodeEntities(parts.filter(Boolean).join(" "))
}

const jsxChildren = async (rt: Runtime, s: RunState, f: Frame, children: readonly TypeScript.JsxChild[]) => {
  const { ts } = rt.program
  return await chain(
    await sequence(s, children, async (a, child): Promise<readonly Outcome<Value | undefined>[]> => {
      if (ts.isJsxText(child)) {
        const text = jsxText(child.text)
        return done(a, text ? literal(text) : undefined)
      }
      if (ts.isJsxExpression(child)) return child.expression === undefined ? done(a, undefined) : await evaluate(rt, a, f, child.expression)
      return await evaluateJsx(rt, a, f, child)
    }),
    async (a, items) =>
      done(
        a,
        items.filter((item): item is Value => item !== undefined)
      )
  )
}

const jsxProps = async (rt: Runtime, s: RunState, f: Frame, props: readonly TypeScript.JsxAttributeLike[]) =>
  await chain(
    await sequence(s, props, async (a, attr): Promise<readonly Outcome<readonly (readonly [string, Value])[]>[]> => {
      const { ts } = rt.program
      if (ts.isJsxSpreadAttribute(attr))
        return await chain(await evaluate(rt, a, f, attr.expression), async (b, spread) => {
          const entries = propertyEntries(b, spread)
          if (entries === undefined) {
            gap(b, attr, "spread JSX attributes have unresolved keys", "react/unstable-list-key")
            gap(b, attr, "spread JSX attributes have unresolved values", "react/provider-key-composition")
          }
          return done(b, entries ?? [])
        })
      const name = attr.name.getText()
      const init = attr.initializer
      if (init === undefined) return done(a, [[name, literal(true)]])
      if (ts.isStringLiteral(init)) return done(a, [[name, literal(decodeEntities(init.text))]])
      if (ts.isJsxExpression(init))
        return await chain(init.expression === undefined ? done(a, UNDEFINED) : await evaluate(rt, a, f, init.expression), async (b, value) => done(b, [[name, value]]))
      return await chain(await evaluateJsx(rt, a, f, init), async (b, value) => done(b, [[name, value]]))
    }),
    async (a, pairs) => done(a, new Map(pairs.flat()))
  )

const HTML_ENTITIES: Readonly<Record<string, string>> = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'", nbsp: "\u00a0" }
const decodeEntities = (text: string): string =>
  text.replace(/&(#(?:x[\da-f]+|\d+)|\w+);/gi, (full, body: string) => {
    if (!body.startsWith("#")) return HTML_ENTITIES[body] ?? full
    const hex = body[1]?.toLowerCase() === "x"
    const code = Number.parseInt(body.slice(hex ? 2 : 1), hex ? 16 : 10)
    return Number.isInteger(code) && code >= 0 && code <= 0x10ffff ? String.fromCodePoint(code) : full
  })

export const evaluateJsx = async (rt: Runtime, s: RunState, f: Frame, n: Jsx): Promise<readonly Outcome<Value>[]> => {
  const { ts } = rt.program
  if (ts.isJsxFragment(n))
    return await chain(await jsxChildren(rt, s, f, n.children), async (a, children) =>
      done(a, { kind: "jsx", id: fresh(a, "jsx"), node: n, tag: "Fragment", props: new Map(), children })
    )
  const open = ts.isJsxElement(n) ? n.openingElement : n
  const tag = open.tagName.getText()
  const type = await jsxTag(rt, s, f, open.tagName)
  return await chain(
    await jsxProps(rt, s, f, [...open.attributes.properties]),
    async (a, props) =>
      await chain(await jsxChildren(rt, a, f, ts.isJsxElement(n) ? n.children : []), async (b, children) => {
        const element: Element = {
          kind: "jsx",
          id: fresh(b, "jsx"),
          node: open,
          tag,
          ...(type !== undefined ? { type } : {}),
          props,
          children: children.length === 0 && props.has("children") ? [props.get("children")!] : children,
        }
        return done(b, element)
      })
  )
}

export const unwrapChildren = (v: Value): readonly Value[] => {
  const value = concrete(v)
  return value.kind === "list" ? value.trials.map((t) => t.output) : value.kind === "jsx" ? value.children : []
}
