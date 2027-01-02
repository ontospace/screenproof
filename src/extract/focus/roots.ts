import { flatMapAsync, forEachAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import type { Expression, FunctionLikeDeclaration, JsxOpeningLikeElement, Node, ParameterDeclaration, SourceFile, Type } from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { imported, isFunction, makeClosure } from "./bindings"
import type { Renderer } from "./commit"
import { libraryPart } from "./libraries"
import { mountFocusTree } from "./mount"
import { initializeFocusModules } from "./modules"
import { Environment, FocusUnsupported, record, siteOf, unknown, type PackageValue, type Scalar, type SourceLocation, type Value } from "./runtime"

interface RenderEntry {
  readonly node: Node
  readonly fn?: FunctionLikeDeclaration
  readonly expression?: Expression
  readonly name: string
  readonly exported: boolean
}
export interface FocusEntry {
  readonly sites: ReadonlyMap<string, SourceLocation>
  readonly renderers: readonly { readonly source: Renderer; readonly label: string }[]
  readonly at: Node
}

const declarationOf = async (program: DataflowProgram, node: Node): Promise<Node | undefined> => {
  const symbol = await program.symbolOf(node)
  return symbol?.valueDeclaration ?? symbol?.declarations?.[0]
}

const origin = async (program: DataflowProgram, node: Node, seen = new Set<Node>()): Promise<PackageValue | undefined> => {
  if (seen.has(node)) return undefined
  seen.add(node)
  const { ts } = program
  const raw = await imported(program, node)
  if (raw && !raw.from.startsWith(".")) return raw
  if (ts.isPropertyAccessExpression(node)) {
    const base = await origin(program, node.expression, seen)
    return base ? { ...base, names: [...base.names, node.name.text] } : undefined
  }
  const decl = await declarationOf(program, node)
  if (decl && ts.isVariableDeclaration(decl) && decl.initializer && (decl.parent.flags & ts.NodeFlags.Const) !== 0)
    return await origin(program, unwrapExpr(ts, decl.initializer), seen)
  if (decl && ts.isBindingElement(decl) && ts.isObjectBindingPattern(decl.parent) && ts.isVariableDeclaration(decl.parent.parent)) {
    const init = decl.parent.parent.initializer
    const base = init && (await origin(program, unwrapExpr(ts, init), seen))
    const member = decl.propertyName ?? decl.name!
    if (base && (ts.isIdentifier(member) || ts.isStringLiteral(member))) return { ...base, names: [...base.names, member.text] }
  }
  return undefined
}

const renderFn = async (program: DataflowProgram, node: Node | undefined, seen = new Set<Node>()): Promise<FunctionLikeDeclaration | undefined> => {
  if (!node || seen.has(node)) return undefined
  seen.add(node)
  const { ts } = program
  if (isFunction(ts, node)) return node.body ? node : undefined
  if (ts.isVariableDeclaration(node)) return await renderFn(program, node.initializer, seen)
  if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node)) return await renderFn(program, await declarationOf(program, node), seen)
  if (ts.isCallExpression(node)) {
    const api = await origin(program, node.expression)
    if (api?.from === "react" && (api.names.at(-1) === "memo" || api.names.at(-1) === "forwardRef")) return await renderFn(program, node.arguments[0], seen)
  }
  if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isNonNullExpression(node))
    return await renderFn(program, node.expression, seen)
  return undefined
}

const isDialogAlias = async (program: DataflowProgram, node: Node, seen = new Set<Node>()): Promise<boolean> => {
  if (seen.has(node)) return false
  seen.add(node)
  const { ts } = program
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return node.text === "dialog"
  if (ts.isConditionalExpression(node)) return (await isDialogAlias(program, node.whenTrue, seen)) || (await isDialogAlias(program, node.whenFalse, seen))
  if (ts.isAsExpression(node) || ts.isParenthesizedExpression(node) || ts.isSatisfiesExpression(node)) return await isDialogAlias(program, node.expression, seen)
  const declaration = await declarationOf(program, node)
  return (
    declaration !== undefined && ts.isVariableDeclaration(declaration) && declaration.initializer !== undefined && (await isDialogAlias(program, declaration.initializer, seen))
  )
}

const hostCandidate = async (program: DataflowProgram, element: JsxOpeningLikeElement): Promise<boolean> => {
  const { ts } = program
  const tag = element.tagName
  const intrinsic = ts.isIdentifier(tag) && /^[a-z]/.test(tag.text)
  if (intrinsic && tag.text === "dialog") return true
  const explicitRole = element.attributes.properties.some((attr) => {
    if (ts.isJsxSpreadAttribute(attr)) {
      if (ts.isObjectLiteralExpression(attr.expression))
        return attr.expression.properties.some((prop) => {
          const name = prop.name
          return name !== undefined && (ts.isIdentifier(name) || ts.isStringLiteral(name)) && (name.text === "role" || name.text === "aria-modal")
        })
      return intrinsic && new Set(["div", "section", "aside", "article", "main"]).has(tag.text)
    }
    if (!ts.isIdentifier(attr.name)) return false
    if (attr.name.text === "aria-modal") return true
    if (attr.name.text !== "role") return false
    const init = attr.initializer
    return !init || !ts.isStringLiteral(init) || init.text === "dialog" || init.text === "alertdialog"
  })
  if (explicitRole || intrinsic) return explicitRole
  if (await isDialogAlias(program, tag)) return true
  const binding = await origin(program, tag)
  if (!binding) return false
  const part = libraryPart(binding)
  if (part?.family === "popover") return false
  if (part?.family === "radix" || part?.family === "alert") return part.part === "Content"
  if (part?.family === "native") return part.part === "Modal"
  if (part?.family === "headless") return part.part === "Root"
  return (
    new Set(["@mui/material", "@mui/material/Dialog", "@chakra-ui/react", "@reach/dialog", "react-modal", "@react-aria/overlays"]).has(binding.from) &&
    (binding.names.some((name) => name === "Modal" || name === "Dialog" || name === "DialogOverlay") || binding.from === "react-modal" || binding.from === "@mui/material/Dialog")
  )
}

const entriesOf = async (program: DataflowProgram, file: SourceFile): Promise<RenderEntry[]> => {
  const { ts } = program
  const out: RenderEntry[] = []
  const exported = (node: Node): boolean => (ts.getCombinedModifierFlags(node as import("../../lang/ts").Declaration) & ts.ModifierFlags.Export) !== 0
  for (const stmt of file.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.body) out.push({ node: stmt, fn: stmt, name: stmt.name?.text ?? "default", exported: exported(stmt) })
    if (ts.isVariableStatement(stmt)) {
      for (const declaration of stmt.declarationList.declarations) {
        if (!declaration.initializer || !ts.isIdentifier(declaration.name)) continue
        const fn = await renderFn(program, declaration.initializer)
        if (fn) out.push({ node: declaration, fn, name: declaration.name.text, exported: exported(stmt) })
        else if (exported(stmt)) out.push({ node: declaration, expression: declaration.initializer, name: declaration.name.text, exported: true })
      }
    }
    if (ts.isExportAssignment(stmt)) {
      const fn = await renderFn(program, stmt.expression)
      out.push({ node: stmt, fn, expression: fn ? undefined : stmt.expression, name: "default", exported: true })
    }
    if (
      ts.isExpressionStatement(stmt) &&
      ts.isCallExpression(stmt.expression) &&
      ts.isPropertyAccessExpression(stmt.expression.expression) &&
      stmt.expression.expression.name.text === "render"
    ) {
      const receiver = stmt.expression.expression.expression
      const initializer = ts.isIdentifier(receiver) ? await declarationOf(program, receiver) : receiver
      const root = initializer && ts.isVariableDeclaration(initializer) ? initializer.initializer : initializer
      const api = root && ts.isCallExpression(root) ? await origin(program, root.expression) : undefined
      if (api?.from === "react-dom/client" && api.names.at(-1) === "createRoot" && stmt.expression.arguments[0])
        out.push({ node: stmt, expression: stmt.expression.arguments[0], name: "React root", exported: true })
    }
  }
  return out
}

interface BodySites {
  readonly sites: Map<string, SourceLocation>
  readonly dependencies: Set<FunctionLikeDeclaration>
  readonly instances: Set<FunctionLikeDeclaration>
}

const bodySites = async (program: DataflowProgram, root: Node): Promise<BodySites> => {
  const { ts } = program
  const sites = new Map<string, SourceLocation>()
  const dependencies = new Set<FunctionLikeDeclaration>()
  const instances = new Set<FunctionLikeDeclaration>()
  const visit = async (node: Node): Promise<void> => {
    if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) {
      if (await hostCandidate(program, node)) {
        const site = siteOf(node)
        sites.set(site.id, site)
      }
      const tag = node.tagName
      const fn = await renderFn(program, tag)
      if (fn && fn !== root) {
        dependencies.add(fn)
        instances.add(fn)
      }
    }
    if (ts.isCallExpression(node)) {
      const fn = await renderFn(program, node.expression)
      if (fn && fn !== root) dependencies.add(fn)
    }
    if (ts.isIfStatement(node) || ts.isConditionalExpression(node)) {
      const condition = ts.isIfStatement(node) ? node.expression : node.condition
      const known = await program.isKnownConstantBool(condition)
      if (known !== undefined) {
        await visit(condition)
        const branch = ts.isIfStatement(node) ? (known ? node.thenStatement : node.elseStatement) : known ? node.whenTrue : node.whenFalse
        if (branch) await visit(branch)
        return
      }
    }
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind
      const known = await program.isKnownConstantBool(node.left)
      if ((known === false && op === ts.SyntaxKind.AmpersandAmpersandToken) || (known === true && op === ts.SyntaxKind.BarBarToken)) {
        await visit(node.left)
        return
      }
    }
    if (node !== root && isFunction(ts, node)) {
      // JSX in handlers and uncalled local functions is not a render entry. Inline array render callbacks are covered below.
      const call = node.parent
      if (!ts.isCallExpression(call) || !ts.isPropertyAccessExpression(call.expression) || !new Set(["map", "flatMap"]).has(call.expression.name.text)) return
    }
    await forEachChildAsync(node, visit)
  }
  await visit(root)
  return { sites, dependencies, instances }
}

const finite = async (program: DataflowProgram, type: Type): Promise<readonly Scalar[] | undefined> => {
  const { ts } = program
  if (type.isUnion()) {
    const values = await mapAsync(type.types, async (part) => await finite(program, part))
    if (values.some((part) => part === undefined)) return undefined
    return [...new Set(values.flatMap((part) => part!))]
  }
  if (type.isStringLiteral() || type.isNumberLiteral()) return [type.value]
  if ((type.flags & ts.TypeFlags.BooleanLiteral) !== 0) return [(await program.checker.typeToString(type)) === "true"]
  if ((type.flags & ts.TypeFlags.Boolean) !== 0) return [false, true]
  if ((type.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) !== 0) return [undefined]
  if ((type.flags & ts.TypeFlags.Null) !== 0) return [null]
  return undefined
}

interface Alternative {
  readonly value: Value
  readonly tokens: readonly string[]
}
const MAX_INPUTS = 48
const alternatives = async (program: DataflowProgram, type: Type, path: string, depth: number): Promise<Alternative[]> => {
  const values = await finite(program, type)
  if (values) return values.map((value) => ({ value, tokens: values.length > 1 ? [`${path}=${String(value)}`] : [] }))
  if (depth < 4 && type.isUnion()) {
    const cases = await flatMapAsync(type.types, async (part) => await alternatives(program, part, path, depth + 1))
    if (cases.length > MAX_INPUTS) throw new FocusUnsupported(undefined, `Focus inputs exceed the ${MAX_INPUTS}-variant bound.`)
    return cases
  }
  if (
    depth < 3 &&
    (type.flags & program.ts.TypeFlags.Object) !== 0 &&
    (await type.getCallSignatures()).length === 0 &&
    !(await program.checker.isArrayType(type)) &&
    !(await program.checker.isTupleType(type))
  ) {
    let partial: { fields: Map<string, Value>; tokens: readonly string[] }[] = [{ fields: new Map(), tokens: [] }]
    for (const property of await program.checker.getPropertiesOfType(type)) {
      const declaration = property.valueDeclaration ?? property.declarations?.[0]
      if (!declaration) continue
      const nextPath = `${path}.${property.name}`
      const propertyType = await program.checker.getTypeOfSymbolAtLocation(property, declaration)
      const choices = await alternatives(program, propertyType, nextPath, depth + 1)
      if (partial.length * choices.length > MAX_INPUTS) throw new FocusUnsupported(undefined, `Focus inputs exceed the ${MAX_INPUTS}-variant bound.`)
      partial = partial.flatMap((row) => choices.map((choice) => ({ fields: new Map(row.fields).set(property.name, choice.value), tokens: [...row.tokens, ...choice.tokens] })))
    }
    return partial.map((item) => ({ value: record(item.fields), tokens: item.tokens }))
  }
  const scalarText = (type.flags & (program.ts.TypeFlags.StringLike | program.ts.TypeFlags.NumberLike | program.ts.TypeFlags.BooleanLike)) !== 0
  return [{ value: unknown(`The input '${path}' has no finite focus model.`, scalarText), tokens: [] }]
}

const parameterAlternatives = async (program: DataflowProgram, parameter: ParameterDeclaration, index: number): Promise<Alternative[]> => {
  if (parameter.initializer && !parameter.type) return [{ value: undefined, tokens: [] }]
  const type = await program.checker.getTypeAtLocation(parameter)
  const hostProps = index === 0 && (type.flags & program.ts.TypeFlags.Any) !== 0 && program.ts.isObjectBindingPattern(parameter.name)
  if (hostProps) {
    const props = new Map(
      parameter.name.elements.flatMap((element) => {
        const key = element.propertyName ?? element.name!
        return program.ts.isIdentifier(key) || program.ts.isStringLiteral(key) ? [[key.text, unknown(`The input '${key.text}' has no finite focus model.`)] as const] : []
      })
    )
    return [{ value: record(props), tokens: [] }]
  }
  return await alternatives(program, type, program.ts.isIdentifier(parameter.name) ? parameter.name.text : `props${index + 1}`, 0)
}

const renderers = async (program: DataflowProgram, entry: RenderEntry): Promise<FocusEntry["renderers"]> => {
  let args: { values: readonly Value[]; tokens: readonly string[] }[] = [{ values: [], tokens: [] }]
  try {
    await forEachAsync(entry.fn?.parameters ?? [], async (parameter, index) => {
      const candidates = await parameterAlternatives(program, parameter, index)
      if (args.length * candidates.length > MAX_INPUTS) throw new FocusUnsupported(parameter, `Focus inputs exceed the ${MAX_INPUTS}-variant bound.`)
      args = args.flatMap((row) => candidates.map((item) => ({ values: [...row.values, item.value], tokens: [...row.tokens, ...item.tokens] })))
    })
  } catch (error) {
    if (!(error instanceof FocusUnsupported)) throw error
    return [
      {
        label: `mount ${entry.name}`,
        source: {
          program,
          at: entry.node,
          render: () => {
            throw error
          },
        },
      },
    ]
  }
  return args.map(({ values, tokens }) => ({
    label: tokens.length === 0 ? `mount ${entry.name}` : `mount ${entry.name} with ${tokens.join(", ")}`,
    source: {
      program,
      at: entry.node,
      initialize: async (rt) => await initializeFocusModules(rt, entry.node.getSourceFile(), entry.node),
      render: async (rt) => {
        const env = new Environment()
        const instance = "root:entry"
        rt.view.instances.add(instance)
        const value = entry.fn ? await rt.call(makeClosure(entry.fn, env), values, entry.node, instance) : entry.expression ? await rt.evaluate(entry.expression, env) : undefined
        await mountFocusTree(rt, value)
      },
    },
  }))
}

export const focusEntries = async (program: DataflowProgram, files: readonly SourceFile[], selected: ReadonlySet<string>): Promise<FocusEntry[]> => {
  const all = await flatMapAsync(files, async (file) => await entriesOf(program, file))
  const cached = new Map<Node, BodySites>()
  const info = async (node: Node): Promise<BodySites> => {
    let value = cached.get(node)
    if (!value) {
      value = await bodySites(program, node)
      cached.set(node, value)
    }
    return value
  }
  const children = new Set<FunctionLikeDeclaration>()
  for (const entry of all) {
    const index = await info(entry.fn ?? entry.expression ?? entry.node)
    for (const child of index.instances) children.add(child)
    for (const child of index.dependencies) if ((await info(child)).sites.size > 0) children.add(child)
  }
  const result: FocusEntry[] = []
  const seen = new Set<Node>()
  for (const entry of all) {
    const body = entry.fn ?? entry.expression ?? entry.node
    if (seen.has(body) || (entry.fn && children.has(entry.fn))) continue
    seen.add(body)
    const pending = [body]
    const visited = new Set<Node>()
    const sites = new Map<string, SourceLocation>()
    for (const node of pending) {
      if (visited.has(node)) continue
      visited.add(node)
      const direct = await info(node)
      for (const [id, site] of direct.sites) sites.set(id, site)
      for (const child of direct.dependencies) pending.push(child)
    }
    if (sites.size === 0 || (!selected.has(entry.node.getSourceFile().fileName) && ![...sites.values()].some((site) => selected.has(`/${site.file}`)))) continue
    result.push({ at: entry.node, sites, renderers: await renderers(program, entry) })
  }
  return result
}
