// Lower the shared JSX trees to markup elements, with the components that they render.
import type { Expression, FunctionLikeDeclaration, JsxAttributeLike, Node, SourceFile } from "../../lang/ts"
import { lineOf, unwrapExpr } from "../../verify/ast-utils"
import { extractJsxTrees } from "../../verify/deep/systems/symbolic-css-dom"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { resolveCssPath } from "../css/paths"
import { readClasses, type ClassReader } from "./classes"
import { mergeClasses, noClasses, transparent, words, type ClassValue, type Draft, type MarkupElement } from "./model"

const passthrough = new Set(["Fragment", "React.Fragment", "Suspense", "React.Suspense", "StrictMode", "React.StrictMode", "Profiler"])

export interface Lowered {
  readonly elements: readonly MarkupElement[]
  readonly slots: readonly { readonly owner: string; readonly slot: MarkupElement }[]
  readonly open: readonly { readonly file: string; readonly line: number; readonly reason: string }[]
}

export const isCssModule = (path: string): boolean => /\.module\.(?:css|scss|sass)$/i.test(path)

const importOf = async (program: DataflowProgram, node: Expression): Promise<{ readonly specifier: string; readonly file: string; readonly name?: string } | undefined> => {
  const { ts } = program
  if (!ts.isIdentifier(node)) return undefined
  const [declaration] = (await program.checker.getSymbolAtLocation(node))?.declarations ?? []
  const name = declaration !== undefined && ts.isImportSpecifier(declaration) ? (declaration.propertyName ?? declaration.name).text : undefined
  for (let cursor: Node | undefined = declaration; cursor !== undefined; cursor = cursor.parent)
    if (ts.isImportDeclaration(cursor) && ts.isStringLiteralLike(cursor.moduleSpecifier))
      return { specifier: cursor.moduleSpecifier.text, file: cursor.getSourceFile().fileName.replace(/^\//, ""), ...(name === undefined || name === "default" ? {} : { name }) }
  return undefined
}

/** Read class expressions of one file with its types and imports. */
export const typedReader = (program: DataflowProgram, scope: string): ClassReader => {
  const find = async (node: Expression): Promise<{ readonly path: string; readonly name?: string } | undefined> => {
    const found = await importOf(program, node)
    if (found === undefined || !isCssModule(found.specifier)) return undefined
    const path = found.specifier.startsWith(".") ? resolveCssPath(found.file, found.specifier) : undefined
    return { path: path ?? found.specifier, ...(found.name === undefined ? {} : { name: found.name }) }
  }
  return {
    ts: program.ts,
    program,
    scope,
    moduleOf: async (node) => {
      const found = await find(node)
      return found?.name === undefined ? found?.path : undefined
    },
    memberOf: async (node) => {
      const found = await find(node)
      return found?.name === undefined ? undefined : `${found.path}#${found.name}`
    },
  }
}

const pathOf = (node: Node): string => node.getSourceFile().fileName.replace(/^\//, "")
const keyOf = (fn: Node): string => `${pathOf(fn)}:${fn.pos}`

export const lowerJsx = async (program: DataflowProgram, source: SourceFile): Promise<Lowered> => {
  const { ts } = program
  const file = pathOf(source)
  const elements: Draft[] = []
  const slots: { owner: string; slot: MarkupElement }[] = []
  const open: { file: string; line: number; reason: string }[] = []
  const byNode = new Map<Node, Draft>()

  const addSlot = (owner: string, parent: Draft | undefined): void => {
    const slot: Draft = {
      file,
      line: parent?.line ?? lineOf(source, 0),
      tag: "slot",
      kind: "slot",
      owner,
      classes: noClasses,
      attributes: new Map(),
      spread: false,
      events: new Set(),
      children: [],
      text: "none",
      ...(parent === undefined ? {} : { parent }),
    }
    parent?.children.push(slot)
    slots.push({ owner, slot })
  }

  const functionOf = (input: Node | undefined): FunctionLikeDeclaration | undefined => {
    if (input === undefined) return undefined
    if (ts.isFunctionDeclaration(input)) return input
    const value = ts.isVariableDeclaration(input) ? input.initializer : ts.isExportAssignment(input) ? input.expression : undefined
    let node = value === undefined ? undefined : unwrapExpr(ts, value)
    // `memo(forwardRef(...))`
    while (node !== undefined && ts.isCallExpression(node) && node.arguments[0] !== undefined) node = unwrapExpr(ts, node.arguments[0] as Expression)
    return node !== undefined && (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) ? node : undefined
  }
  const named = (fn: Node): boolean => {
    if (ts.isFunctionDeclaration(fn)) return fn.name === undefined || /^[A-Z]/.test(fn.name.text)
    for (let cursor: Node | undefined = fn.parent; cursor !== undefined; cursor = cursor.parent) {
      if (ts.isVariableDeclaration(cursor)) return ts.isIdentifier(cursor.name) && /^[A-Z]/.test(cursor.name.text) && functionOf(cursor) === fn
      if (ts.isExportAssignment(cursor)) return functionOf(cursor) === fn
      if (!ts.isCallExpression(cursor) && !ts.isParenthesizedExpression(cursor) && !ts.isAsExpression(cursor)) return false
    }
    return false
  }
  const ownerOf = (node: Node): string => {
    for (let cursor: Node | undefined = node; cursor !== undefined; cursor = cursor.parent) {
      // JSX in an attribute renders at a place that the receiver decides.
      if (ts.isJsxAttribute(cursor)) return `${file}:attribute at ${cursor.pos}`
      if ((ts.isFunctionDeclaration(cursor) || ts.isArrowFunction(cursor) || ts.isFunctionExpression(cursor)) && named(cursor)) return keyOf(cursor)
    }
    return `${file}:markup at ${node.pos}`
  }
  const isProps = async (node: Expression): Promise<boolean> => {
    const symbol = await program.symbolOf(node)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    return declaration !== undefined && (ts.isParameter(declaration) || (ts.isBindingElement(declaration) && declaration.dotDotDotToken !== undefined))
  }

  const trees = [...extractJsxTrees(ts, source)]
  const fromAttributes = (node: Node): void => {
    if (ts.isJsxAttribute(node) && node.initializer !== undefined) trees.push(...extractJsxTrees(ts, source, node.initializer))
    ts.forEachChild(node, fromAttributes)
  }
  fromAttributes(source)

  for (const tree of trees) {
    const made: Draft[] = []
    const owner = tree[0]?.node === undefined ? file : ownerOf(tree[0].node.parent)
    for (const item of tree) {
      const jsx = item.node!
      const host = /^[a-z][a-z0-9-]*$/.test(item.tag)
      const at = { file, line: item.line }
      const values: ClassValue[] = []
      let spread = false
      let inline: ReadonlyMap<string, string> | undefined = new Map()
      const reader = typedReader(program, owner)
      for (const attribute of jsx.attributes.properties as readonly JsxAttributeLike[]) {
        if (ts.isJsxSpreadAttribute(attribute)) {
          spread = true
          if (await isProps(attribute.expression)) values.push({ parts: [], forwards: true })
          else {
            const type = await program.checker.getTypeAtLocation(attribute.expression)
            const names = (await program.checker.getPropertiesOfType(type)).map(({ name }) => name)
            if (names.length === 0 || names.includes("className")) values.push({ parts: [], open: `'{...${attribute.expression.getText()}}' can set the class` })
          }
          continue
        }
        const name = attribute.name.getText(source)
        const value = attribute.initializer
        const expression = value !== undefined && ts.isJsxExpression(value) ? value.expression : undefined
        if (name === "className" || name === "class") {
          if (value !== undefined && ts.isStringLiteral(value)) values.push({ parts: [{ when: { kind: "true" }, names: words(value.text) }] })
          else if (expression !== undefined) values.push(await readClasses(reader, expression))
        }
        if (name === "style") {
          const object = expression === undefined ? undefined : unwrapExpr(ts, expression)
          inline = object !== undefined && ts.isObjectLiteralExpression(object) && object.properties.length === item.inline.size ? item.inline : undefined
        }
        if (name === "dangerouslySetInnerHTML") open.push({ ...at, reason: "'dangerouslySetInnerHTML' inserts markup" })
      }
      let target: string | undefined
      if (!host) {
        const symbol = await program.symbolOf(jsx.tagName)
        const fn = functionOf(symbol?.valueDeclaration ?? symbol?.declarations?.[0])
        target = passthrough.has(item.tag) || item.tag.endsWith(".Provider") ? transparent : fn === undefined ? undefined : keyOf(fn)
        if (target === undefined) open.push({ ...at, reason: `the component '${item.tag}' has no source in the project` })
      }
      const children = ts.isJsxOpeningElement(jsx) && ts.isJsxElement(jsx.parent) ? jsx.parent.children : []
      const literal = children.some((child) => ts.isJsxText(child) && child.text.trim() !== "")
      const parent = item.parentIndex === undefined ? undefined : made[item.parentIndex]
      const element: Draft = {
        ...at,
        tag: item.tag,
        kind: host ? "host" : "component",
        ...(target === undefined ? {} : { target }),
        owner,
        classes: values.length === 0 ? noClasses : mergeClasses(values),
        attributes: item.attributes,
        spread,
        events: new Set([...item.attributes.keys()].filter((name) => name.startsWith("on")).map((name) => name.slice(2))),
        ...(inline === undefined || spread ? {} : { inline }),
        ...(parent === undefined ? {} : { parent }),
        children: [],
        text: literal ? "always" : item.open ? "maybe" : "none",
      }
      parent?.children.push(element)
      made.push(element)
      elements.push(element)
      byNode.set(jsx, element)
      if (spread && children.length === 0) addSlot(owner, element)
    }
  }

  // `{children}` marks the place of the children of a component.
  const visit = (node: Node): void => {
    if (ts.isIdentifier(node) && node.text === "children" && !ts.isBindingElement(node.parent) && !ts.isPropertySignature(node.parent) && !ts.isJsxAttribute(node.parent)) {
      let cursor: Node | undefined = node.parent
      while (cursor !== undefined && !ts.isJsxElement(cursor) && !ts.isFunctionDeclaration(cursor) && !ts.isArrowFunction(cursor)) cursor = cursor.parent
      addSlot(ownerOf(node), cursor !== undefined && ts.isJsxElement(cursor) ? byNode.get(cursor.openingElement) : undefined)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  return { elements, slots, open }
}
