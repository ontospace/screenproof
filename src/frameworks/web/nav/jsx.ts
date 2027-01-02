import type { JsxElement, JsxFragment, JsxSelfClosingElement, JsxChild } from "../../../lang/ts"
import type { Frame, VM } from "./vm"
import { Boundary } from "./model"
import { RecordValue, VirtualElement, type Evaluation, type Value } from "./values"

const children = async function* (vm: VM, source: readonly JsxChild[], frame: Frame): Evaluation<Value[]> {
  const values: Value[] = []
  for (const child of source) {
    if (vm.ts.isJsxText(child)) values.push(child.text)
    else if (vm.ts.isJsxExpression(child)) {
      if (child.expression) values.push(yield* vm.eval(child.expression, frame))
    } else values.push(yield* jsx(vm, child, frame))
  }
  return values
}

export const jsx = async function* (vm: VM, node: JsxElement | JsxSelfClosingElement | JsxFragment, frame: Frame): Evaluation {
  const { ts } = vm
  if (ts.isJsxFragment(node)) return yield* children(vm, node.children, frame)
  const open = ts.isJsxElement(node) ? node.openingElement : node
  const name = open.tagName
  const props = new Map<string, Value>()
  for (const attr of open.attributes.properties) {
    if (ts.isJsxSpreadAttribute(attr)) {
      const value = yield* vm.eval(attr.expression, frame)
      if (!(value instanceof RecordValue) || value.type !== "Object") throw new Boundary("The JSX spread does not have a known property set.", attr)
      for (const [key, item] of value.fields) props.set(key, item)
      continue
    }
    if (!ts.isIdentifier(attr.name)) throw new Boundary("The JSX attribute namespace is outside the DOM model.", attr)
    const init = attr.initializer
    const value =
      init === undefined
        ? true
        : ts.isStringLiteral(init)
          ? init.text
          : ts.isJsxExpression(init)
            ? init.expression === undefined
              ? undefined
              : yield* vm.eval(init.expression, frame)
            : yield* jsx(vm, init, frame)
    props.set(attr.name.text, value)
  }
  const content = ts.isJsxElement(node) ? yield* children(vm, node.children, frame) : []
  if (ts.isIdentifier(name) && (name.text[0] === name.text[0]?.toLowerCase() || name.text.includes("-"))) return new VirtualElement(name.text, props, content, node)
  if (!ts.isIdentifier(name) && !ts.isPropertyAccessExpression(name)) throw new Boundary("The JSX tag cannot be bound to a local component.", name)
  const attributes = new RecordValue()
  for (const [key, value] of props) attributes.fields.set(key, value)
  if (content.length > 0) attributes.fields.set("children", content.length === 1 ? content[0] : content)
  return await vm.invoke(yield* vm.eval(name, frame), [attributes], name)
}
