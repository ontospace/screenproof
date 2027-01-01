import { flatMapAsync, mapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { callTranslation, prop } from "./i18n-adapters"
import { invokeValue, observeEscapedCallback } from "./i18n-calls"
import { evaluate, flat, step } from "./i18n-expressions"
import { allocate, cap, hasKind, markOpen, opaque, type Context, type State, type Step, type Value } from "./i18n-model"

type Jsx = ts.JsxElement | ts.JsxSelfClosingElement | ts.JsxFragment
type AttributePath = { state: State; fields: Map<string, Value>; exception?: Step; open?: string }

const attributePaths = async (ctx: Context, state: State, attributes: ts.JsxAttributes): Promise<AttributePath[]> => {
  const { ts: api } = ctx.execution.program
  let paths: AttributePath[] = [{ state, fields: new Map() }]
  for (const attribute of attributes.properties) {
    paths = cap(
      ctx,
      attribute,
      await flatMapAsync(paths, async (row): Promise<AttributePath[]> => {
        if (row.exception) return [row]
        if (api.isJsxSpreadAttribute(attribute)) {
          return (await evaluate(ctx, row.state, attribute.expression)).map((spread) => {
            if (spread.thrown) return { ...row, state: spread.state, exception: spread }
            const record = hasKind(spread.value, "ref") ? spread.state.heap.get(spread.value.id) : undefined
            if (!record || record.open) {
              const open = "unbounded JSX attribute spread"
              const fields = new Map([...row.fields].map(([key, value]) => [key, opaque(open, hasKind(value, "translator"))]))
              return { state: spread.state, fields: new Map([...fields, ...(record?.fields ?? [])]), open }
            }
            return { ...row, state: spread.state, fields: new Map([...row.fields, ...record.fields]) }
          })
        }
        const name = attribute.name.getText()
        const value = attribute.initializer
        const results = !value
          ? step(row.state, true)
          : api.isStringLiteral(value)
            ? step(row.state, value.text)
            : api.isJsxExpression(value)
              ? value.expression
                ? await evaluate(ctx, row.state, value.expression)
                : step(row.state, undefined)
              : await evaluateJsx(ctx, row.state, value)
        return results.map((result) =>
          result.thrown ? { ...row, state: result.state, exception: result } : { ...row, state: result.state, fields: new Map([...row.fields, [name, result.value]]) }
        )
      })
    )
  }
  return paths
}

const childPaths = async (ctx: Context, state: State, node: Jsx): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  const children = api.isJsxSelfClosingElement(node) ? [] : node.children
  let paths = step(state, opaque("JSX element"))
  for (const child of children) {
    if (api.isJsxText(child)) continue
    paths = await flat(ctx, child, paths, async (row) => {
      if (api.isJsxExpression(child)) {
        if (!child.expression) return [row]
        return await mapAsync(await evaluate(ctx, row.state, child.expression), async (result) => {
          if (!result.thrown) await observeEscapedCallback(ctx, result.state, child, result.value)
          return result
        })
      }
      return await evaluateJsx(ctx, row.state, child)
    })
  }
  return paths
}

export const evaluateJsx = async (ctx: Context, state: State, node: Jsx): Promise<Step[]> => {
  const { ts: api } = ctx.execution.program
  if (api.isJsxFragment(node)) return await childPaths(ctx, state, node)
  const opening = api.isJsxElement(node) ? node.openingElement : node
  const tag = opening.tagName
  const tagName = tag.getText()
  const targets = (api.isIdentifier(tag) && /^[a-z]/.test(tag.text)) || api.isJsxNamespacedName(tag) ? step(state, undefined) : await evaluate(ctx, state, tag)
  return await flat(
    ctx,
    opening,
    targets,
    async (target) =>
      await flatMapAsync(await attributePaths(ctx, target.state, opening.attributes), async (row) => {
        if (row.exception) return [row.exception]
        return await flat(ctx, node, await childPaths(ctx, row.state, node), async (child) => {
          const fields = new Map(row.fields)
          if (api.isJsxElement(node) && node.children.length) fields.set("children", child.value)
          const props = allocate(ctx, child.state, fields, undefined, row.open)
          if (hasKind(target.value, "closure")) return await invokeValue(ctx, child.state, opening, target.value, [props], tagName)
          if (hasKind(target.value, "adapter")) {
            const { packageName, name } = target.value
            if (packageName === "react-intl" && name === "FormattedMessage") {
              return step(child.state, await callTranslation(ctx, child.state, opening, { kind: "translator", api: "react-intl", namespaces: [], prefix: "" }, [props], tagName))
            }
            if (packageName === "react-i18next" && name === "Trans") {
              const key = await prop(ctx, child.state, props, "i18nKey")
              if (key === undefined) {
                markOpen(ctx, opening, "Trans without an i18nKey derives its key from runtime children and configuration.", tagName)
                return step(child.state, opaque("translated JSX element"))
              }
              const translation = fields.get("t") ?? { kind: "translator", api: "i18next", namespaces: [], prefix: "" }
              return await invokeValue(ctx, child.state, opening, translation, [key, props], tagName)
            }
          }
          for (const attribute of fields.values()) await observeEscapedCallback(ctx, child.state, opening, attribute)
          return step(child.state, opaque("JSX element"))
        })
      })
  )
}
