import { flatMapAsync } from "../../lang/ts/async"
import { parseSource } from "../../lang/ts/client"
import type { JsxAttribute, JsxChild, JsxElement, JsxFragment, JsxSelfClosingElement, Node } from "../../lang/ts"
import { literal } from "../hydration/terms"
import type { Execution } from "./execution-types"
import { bounded, builtin, copyFields, done, EMPTY_PROPS, opaque, path, scalar, setField, UNDEFINED, type Element, type Path, type Props, type State, type Value } from "./model"
import { recordFromArray, spreadProps } from "./properties"

type Jsx = JsxElement | JsxSelfClosingElement | JsxFragment

const jsxString = async (ex: Execution, raw: string, text: string, attribute: boolean): Promise<string> => {
  if (!text.includes("&") && (attribute || (!text.includes("\n") && !text.includes("\r")))) return text
  const cache = ex.model.jsxText
  const key = `${attribute}:${raw}`
  const known = cache.get(key)
  if (known !== undefined) return known
  const { ts } = ex.model.program
  const fixture = attribute ? `const p = <div x=${raw} />` : `const p = <div>${raw}</div>`
  const emitted = await ts.transpileModule(fixture, "literal.tsx", { target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.React, jsxFactory: "el" })
  const source = await parseSource("literal.js", emitted)
  const statement = source.statements[0]
  const initializer = statement && ts.isVariableStatement(statement) ? statement.declarationList.declarations[0]?.initializer : undefined
  const call = initializer && ts.isCallExpression(initializer) ? initializer : undefined
  const props = call?.arguments[1]
  const field = props && ts.isObjectLiteralExpression(props) ? props.properties[0] : undefined
  const child = call?.arguments[2]
  const result = attribute
    ? field && ts.isPropertyAssignment(field) && ts.isStringLiteral(field.initializer)
      ? field.initializer.text
      : text
    : child && ts.isStringLiteral(child)
      ? child.text
      : call
        ? ""
        : text
  if (cache.size < 512) cache.set(key, result)
  return result
}

const jsxAttributeValue = async (ex: Execution, state: State, attr: JsxAttribute): Promise<Path[]> => {
  const { ts } = ex.model.program
  const init = attr.initializer
  if (!init) return done(state, scalar(literal(true)))
  if (ts.isStringLiteral(init)) return done(state, scalar(literal(await jsxString(ex, init.getText(), init.text, true))))
  if (ts.isJsxExpression(init)) return init.expression ? await ex.evaluate(state, init.expression) : done(state, UNDEFINED)
  return await ex.evaluate(state, init)
}

export const sequence = async <I, T>(
  ex: Execution,
  initial: Path<T[]>[],
  inputs: readonly I[],
  at: Node,
  append: (path: Path<T[]>, input: I) => Path<T[]>[] | Promise<Path<T[]>[]>
): Promise<Path<T[]>[]> => {
  let states = initial
  for (const input of inputs) states = bounded(ex.model, at, await flatMapAsync(states, async (prior) => await append(prior, input)))
  return states
}

const pushChildValues = async (ex: Execution, children: readonly JsxChild[], at: Node, state: State): Promise<Path<Value[]>[]> =>
  await sequence(ex, done<Value[]>(state, []), children, at, async (prior, child) => {
    if (prior.value.some((value) => value.kind === "throw")) return [prior]
    const { ts } = ex.model.program
    if (ts.isJsxText(child)) {
      const text = await jsxString(ex, child.text, child.text, false)
      return text.length === 0 ? [prior] : done(prior.state, [...prior.value, scalar(literal(text))])
    }
    const expression = ts.isJsxExpression(child) ? child.expression : child
    if (!expression) return [prior]
    return (await ex.evaluate(prior.state, expression)).map((next) => path(next.state, [...prior.value, next.value]))
  })

export const emitElement = (ex: Execution, state: State, target: Value, props: Props, children: readonly Value[], at: Node): Path => {
  const element: Element = { kind: "element", target, props, children, node: at, id: state.nextId }
  const next = path({ ...state, nextId: state.nextId + 1 }, element)
  const observed = ex.model.observed.elements
  const states = observed.get(at) ?? []
  if (states.length === 0) observed.set(at, states)
  if (states.length < ex.model.maxPaths) states.push(next)
  else if (states.length === ex.model.maxPaths) {
    // Keep a marker so one repeated element site yields one bound diagnostic.
    states.push(next)
  }
  return next
}

export const jsxElement = async (ex: Execution, state: State, node: Jsx): Promise<Path[]> => {
  const { ts } = ex.model.program
  if (ts.isJsxFragment(node)) {
    return (await pushChildValues(ex, node.children, node, state)).map(({ state: next, value: children }) => {
      const failed = children.find((value) => value.kind === "throw")
      return failed ? path(next, failed) : emitElement(ex, next, builtin("fragment"), EMPTY_PROPS, children, node)
    })
  }
  const open = ts.isJsxElement(node) ? node.openingElement : node
  const tag = open.tagName
  const spelling = ts.isIdentifier(tag) ? tag.text : ""
  const first = spelling.charCodeAt(0)
  const intrinsic = (first >= 97 && first <= 122) || spelling.includes("-")
  const targets = intrinsic
    ? done(state, scalar(literal(spelling)))
    : ts.isJsxNamespacedName(tag)
      ? done(state, opaque("Namespaced JSX tags have no modeled host target."))
      : await ex.evaluate(state, tag)
  return await flatMapAsync(targets, async (target) => {
    if (target.value.kind === "throw") return [target]
    let configs = done<Props | Value>(target.state, EMPTY_PROPS)
    for (const attr of open.attributes.properties) {
      configs = bounded(
        ex.model,
        attr,
        await flatMapAsync(configs, async (item) => {
          if ("kind" in item.value) return [item]
          const props = item.value
          if (ts.isJsxSpreadAttribute(attr)) {
            return await flatMapAsync(await ex.evaluate(item.state, attr.expression), async (read): Promise<Path<Props | Extract<Value, { kind: "throw" }>>[]> =>
              read.value.kind === "throw"
                ? [path(read.state, read.value)]
                : (await spreadProps(ex, read.state, read.value, attr)).map((spread) => path(spread.state, copyFields(props, spread.value, attr)))
            )
          }
          return (await jsxAttributeValue(ex, item.state, attr)).map(({ state: next, value }) =>
            path(next, value.kind === "throw" ? value : setField(props, attr.name.getText(), value, attr))
          )
        })
      )
    }
    return await flatMapAsync(configs, async (config) => {
      if ("kind" in config.value) return [path(config.state, config.value)]
      const props = config.value
      const children = ts.isJsxElement(node) ? node.children : []
      return (await pushChildValues(ex, children, node, config.state)).map(({ state: next, value }) => {
        const thrown = value.find((child) => child.kind === "throw")
        if (thrown) return path(next, thrown)
        const field = props.fields.get("children")
        if (value.length === 0) return emitElement(ex, next, target.value, props, field ? [field.value] : [], open)
        const childProp = value.length === 1 ? path(next, value[0]!) : recordFromArray(next, value, open)
        return emitElement(ex, childProp.state, target.value, setField(props, "children", childProp.value, open), value, open)
      })
    })
  })
}

export const factoryElement = async (ex: Execution, state: State, args: readonly Value[], at: Node, automatic: boolean): Promise<Path[]> => {
  const { ts } = ex.model.program
  if (args[0] === undefined) return done(state, opaque("A React element factory call omits the element type."))
  const target = args[0]
  return (await spreadProps(ex, state, args[1] ?? UNDEFINED, at)).map((spread) => {
    const direct = ts.isCallExpression(at) ? at.arguments[1] : undefined
    const fields = new Map(
      [...spread.value.fields].map(([name, field]) => [
        name,
        {
          ...field,
          node: direct && field.node.getSourceFile() === at.getSourceFile() && field.node.pos >= direct.pos && field.node.end <= direct.end ? field.node : at,
        },
      ])
    )
    let props = { ...spread.value, fields }
    let next = spread.state
    const argumentsChildren = automatic ? [] : args.slice(2)
    if (argumentsChildren.length > 0) {
      const value = argumentsChildren.length === 1 ? path(next, argumentsChildren[0]!) : recordFromArray(next, argumentsChildren, at)
      next = value.state
      props = { ...props, fields: new Map(setField(props, "children", value.value, at).fields) }
    }
    const propChildren = props.fields.get("children")
    const children = argumentsChildren.length > 0 ? argumentsChildren : propChildren ? [propChildren.value] : []
    return emitElement(ex, next, target, props, children, at)
  })
}
