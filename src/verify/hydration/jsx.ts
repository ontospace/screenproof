import { flatMapAsync } from "../../lang/ts/async"
import { parseSource } from "../../lang/ts/client"
import type { JsxAttribute, JsxAttributeLike, JsxChild, JsxElement, JsxFragment, JsxSelfClosingElement, JsxTagNameExpression, Node } from "../../lang/ts"
import { readObjectFields, type Execution } from "./execute"
import { allocate, attachIssue, branch, cap, isError, isOpaque, opaque, scalar, sourceSite, UNDEFINED, type Branch, type RenderState, type Value } from "./render-ir"
import { literal } from "./terms"

const decodeCache = new Map<string, string>()
const decodeText = async (ex: Execution, text: string, attr: boolean): Promise<string> => {
  if (!text.includes("&") && (attr || (!text.includes("\n") && !text.includes("\r")))) return text
  const key = `${attr}:${text}`
  const known = decodeCache.get(key)
  if (known !== undefined) return known
  const { ts } = ex.ctx.program
  // Use the same JSX literal lowering as the TypeScript emit path (including
  // named HTML entities and multiline JSX whitespace). Never execute the transpile.
  const synthetic = attr ? `const v = <div data-value="${text}" />` : `const v = <div>${text}</div>`
  const emitted = await ts.transpileModule(synthetic, "text.tsx", { jsx: ts.JsxEmit.React, target: ts.ScriptTarget.ES2022, jsxFactory: "element" })
  const file = await parseSource("text.js", emitted)
  const stmt = file.statements[0]
  const decl = stmt && ts.isVariableStatement(stmt) ? stmt.declarationList.declarations[0] : undefined
  const call = decl?.initializer
  let result = text
  if (call && ts.isCallExpression(call)) {
    const props = call.arguments[1]
    if (attr && props && ts.isObjectLiteralExpression(props)) {
      const property = props.properties[0]
      if (property && ts.isPropertyAssignment(property) && ts.isStringLiteral(property.initializer)) result = property.initializer.text
    } else if (!attr) {
      const child = call.arguments[2]
      if (child === undefined) result = ""
      else if (ts.isStringLiteral(child)) result = child.text
    }
  }
  if (decodeCache.size >= 512) decodeCache.clear()
  decodeCache.set(key, result)
  return result
}

const tag = async (ex: Execution, state: RenderState, node: JsxTagNameExpression): Promise<Branch<string | Value>[]> => {
  const { ts } = ex.ctx.program
  if (ts.isIdentifier(node) && /^[a-z]/.test(node.text)) return [branch(state, node.text)]
  if (ts.isJsxNamespacedName(node)) return [branch(state, opaque(node, "Namespaced JSX tags are outside the React DOM model."))]
  return await ex.evaluate(state, node)
}

const attributeValue = async (ex: Execution, state: RenderState, node: JsxAttribute): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const init = node.initializer
  if (init === undefined) return [branch(state, scalar(literal(true)))]
  if (ts.isStringLiteral(init)) {
    const raw = init.getText(init.getSourceFile())
    // Preserve the original quote style during entity decoding.
    const value = raw.startsWith("'") ? await decodeText(ex, init.text.replaceAll('"', "&quot;"), true) : await decodeText(ex, init.text, true)
    return [branch(state, scalar(literal(value)))]
  }
  if (ts.isJsxExpression(init)) return init.expression ? await ex.evaluate(state, init.expression) : [branch(state, UNDEFINED)]
  return [branch(state, opaque(init, "Unsupported JSX attribute initializer."))]
}

const propList = async (ex: Execution, state: RenderState, attributes: readonly JsxAttributeLike[]): Promise<Branch<ReadonlyMap<string, Value>>[]> => {
  const { ts } = ex.ctx.program
  let results: Branch<ReadonlyMap<string, Value>>[] = [branch(state, new Map())]
  for (const attr of attributes) {
    results = cap(
      ex.ctx,
      attr,
      await flatMapAsync(results, async (prior) => {
        if ([...prior.value.values()].some(isError)) return [prior]
        if (ts.isJsxAttribute(attr)) {
          return (await attributeValue(ex, prior.state, attr)).map((result) => branch(result.state, new Map(prior.value).set(attr.name.getText(), result.value)))
        }
        return (await ex.evaluate(prior.state, attr.expression)).map((result) => {
          if (isError(result.value)) return branch(result.state, new Map(prior.value).set("error", result.value))
          const fields = readObjectFields(result.state, result.value)
          return fields
            ? branch(result.state, new Map([...prior.value, ...fields]))
            : branch(attachIssue(result.state, sourceSite(attr), "Cannot lower JSX props produced by a dynamic spread."), prior.value)
        })
      })
    )
  }
  return results
}

const childrenOf = async (ex: Execution, state: RenderState, children: readonly JsxChild[], parent: Node): Promise<Branch<readonly Value[]>[]> => {
  const { ts } = ex.ctx.program
  let results: Branch<readonly Value[]>[] = [branch(state, [])]
  for (const child of children) {
    results = cap(
      ex.ctx,
      parent,
      await flatMapAsync(results, async (prior) => {
        if (prior.value.some(isError)) return [prior]
        if (ts.isJsxText(child)) {
          const text = await decodeText(ex, child.text, false)
          return [branch(prior.state, text.length ? [...prior.value, scalar(literal(text))] : prior.value)]
        }
        if (ts.isJsxExpression(child) && child.expression === undefined) return [prior]
        return (await ex.evaluate(prior.state, ts.isJsxExpression(child) ? child.expression! : child)).map((result) => branch(result.state, [...prior.value, result.value]))
      })
    )
  }
  return results
}

export const lowerJsx = async (ex: Execution, state: RenderState, node: JsxElement | JsxFragment | JsxSelfClosingElement): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const open = ts.isJsxElement(node) ? node.openingElement : ts.isJsxSelfClosingElement(node) ? node : undefined
  const targets = open ? await tag(ex, state, open.tagName) : [branch(state, { tag: "builtin", name: "react.Fragment" } as Value)]
  const children = ts.isJsxSelfClosingElement(node) ? [] : node.children
  return cap(
    ex.ctx,
    node,
    await flatMapAsync(targets, async (candidate) => {
      if (typeof candidate.value !== "string" && (isError(candidate.value) || isOpaque(candidate.value))) return [branch(candidate.state, candidate.value)]
      return await flatMapAsync(await propList(ex, candidate.state, open?.attributes.properties ?? []), async (attributes) => {
        const error = [...attributes.value.values()].find(isError)
        if (error) return [branch(attributes.state, error)]
        return (await childrenOf(ex, attributes.state, children, node)).map((result) => {
          const thrown = result.value.find(isError)
          if (thrown) return branch(result.state, thrown)
          const identity = allocate(ex.ctx, result.state, node)
          const props = new Map(attributes.value)
          if (result.value.length === 1) props.set("children", result.value[0]!)
          else if (result.value.length > 1) props.set("children", { tag: "array", ref: identity.value + "/children", items: result.value })
          return branch(identity.state, { tag: "element", target: candidate.value, node, site: sourceSite(node), props, ref: identity.value })
        })
      })
    })
  )
}
