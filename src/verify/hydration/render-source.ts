import { flatMapAsync, forEachChildAsync } from "../../lang/ts/async"
import type { Node, SourceFile, Type } from "../../lang/ts"
import { computeDigest, type ProofLevel } from "../../receipt"
import { loadTypeScript, unwrapExpr } from "../ast-utils"
import { createDataflowProgram, getOrCreateDataflowProgram, type DataflowFile, type DataflowProgram } from "../ts-dataflow"
import { Execution } from "./execute"
import { mount, type MountResult } from "./mount"
import { attachIssue, allocate, branch, initialState, opaque, sourceSite, type Branch, type RenderContext, type Site, type Value } from "./render-ir"
import { materialize } from "./render-values"
import { functionNode, initializeModule, reactImportName, readIdentifier, readModuleBinding } from "./scope"

export interface ProjectRenderOptions {
  readonly fileName?: string
  readonly sourceFile?: SourceFile
  readonly projectFiles?: readonly DataflowFile[]
  readonly program?: DataflowProgram
  readonly entryPoints?: readonly string[]
  readonly maxPaths?: number
  /** A resolved JSX root at an actual renderer call. Re-evaluate its props in
   * each environment, instead of generalizing a closed mount to all inputs. */
  readonly mountExpression?: import("../../lang/ts").JsxElement | import("../../lang/ts").JsxSelfClosingElement | import("../../lang/ts").CallExpression
}

export interface RenderProof {
  readonly bounds?: readonly import("../../receipt").ProofBound[]
  readonly ruleId: string
  readonly subject: string
  readonly property: string
  readonly level: ProofLevel
  readonly detail: string
}

export interface RenderInconclusive {
  readonly ruleId: string
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly reason: string
}

export interface RenderEntry {
  readonly name: string
  readonly site: Site
  readonly node: Node
  readonly module: SourceFile
}

interface RenderProgram {
  readonly program: DataflowProgram
  readonly entries: readonly RenderEntry[]
  readonly inputDigest: string
}

const JSX_FACTORIES = new Set(["createElement", "jsx", "jsxs", "jsxDEV", "memo", "forwardRef", "lazy"])
const NON_RENDER_RETURNS = new Set(["createContext", "useEffect", "useLayoutEffect", "useInsertionEffect", "useImperativeHandle", "useDebugValue"])

const renderCandidate = async (program: DataflowProgram, root: Node): Promise<boolean> => {
  const { ts } = program
  const seen = new Set<Node>()
  const inReactType = async (node: Node): Promise<boolean> => {
    if (!ts.isTypeReferenceNode(node)) return false
    const type = node.typeName
    const name = ts.isIdentifier(type)
      ? await reactImportName({ program }, type)
      : ts.isIdentifier(type.left) && (await reactImportName({ program }, type.left)) === "*"
        ? type.right.text
        : undefined
    return name !== undefined && ["FC", "FunctionComponent", "ComponentType", "JSXElementConstructor", "ReactElement", "ReactNode"].includes(name)
  }
  const check = async (node: Node): Promise<boolean> => {
    if (seen.has(node) || seen.size > 3000) return false
    seen.add(node)
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node) || (await inReactType(node))) return true
    if (functionNode({ program }, node)) {
      if (node.type && (await inReactType(node.type))) return true
      return node.body ? await check(node.body) : false
    }
    if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node)) {
      const symbol = await program.symbolOf(ts.isIdentifier(node) ? node : node.name)
      const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
      if (declaration && (ts.isVariableDeclaration(declaration) || functionNode({ program }, declaration)) && (await check(declaration))) return true
      if (ts.isIdentifier(node)) return false
    }
    if (ts.isCallExpression(node)) {
      const callee = unwrapExpr(ts, node.expression)
      const name = ts.isIdentifier(callee)
        ? await reactImportName({ program }, callee)
        : ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && (await reactImportName({ program }, callee.expression)) === "*"
          ? callee.name.text
          : undefined
      if (name && JSX_FACTORIES.has(name)) return true
      if (name && NON_RENDER_RETURNS.has(name)) return false
    }
    return (await forEachChildAsync(node, async (child) => (await check(child)) || undefined)) === true
  }
  return await check(root)
}

const locate = async (program: DataflowProgram, source: SourceFile, names: readonly string[] | undefined): Promise<RenderEntry[]> => {
  const { ts, checker } = program
  const module = await checker.getSymbolAtLocation(source)
  const exports = module ? await checker.getExportsOfModule(module) : []
  const candidates: RenderEntry[] = []
  const wanted = new Set(names)
  const add = async (name: string, declaration: Node): Promise<void> => {
    if (names ? !wanted.has(name) : !/^(?:[A-Z]|default$)/.test(name) || !(await renderCandidate(program, declaration))) return
    if (candidates.some((entry) => entry.node === declaration && entry.name === name)) return
    candidates.push({ name, node: declaration, module: source, site: sourceSite(declaration) })
  }
  for (const exported of exports) {
    const resolved = (exported.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(exported) : exported
    const declaration = resolved.valueDeclaration ?? resolved.declarations?.[0]
    if (declaration && (functionNode({ program }, declaration) || ts.isVariableDeclaration(declaration) || ts.isExportAssignment(declaration)))
      await add(exported.name, declaration)
  }
  if (!exports.length || names) {
    for (const statement of source.statements) {
      if (ts.isFunctionDeclaration(statement) && statement.name && statement.body) await add(statement.name.text, statement)
      if (!ts.isVariableStatement(statement)) continue
      for (const declaration of statement.declarationList.declarations) {
        if (ts.isIdentifier(declaration.name) && declaration.initializer) await add(declaration.name.text, declaration)
      }
    }
  }
  return candidates
}

const programDigests = new WeakMap<DataflowProgram, string>()
const digestProgram = (program: DataflowProgram): string => {
  const found = programDigests.get(program)
  if (found) return found
  const files = program.program
    .getSourceFiles()
    .map((file) => [file.fileName, computeDigest(file.text)])
    .toSorted((left, right) => left[0]!.localeCompare(right[0]!))
  const digest = computeDigest(JSON.stringify(files))
  programDigests.set(program, digest)
  return digest
}

export const prepareRender = async (source: string, opts: ProjectRenderOptions): Promise<RenderProgram | undefined> => {
  const ts = await loadTypeScript()
  if (!ts) return undefined
  const path = opts.fileName ?? opts.sourceFile?.fileName ?? "component.tsx"
  const files = opts.projectFiles
  let program = opts.program
  let file = program?.getSourceFile(path)
  if (file?.text !== source) {
    const batch = files?.some((item) => item.path === path && item.code === source) ? files : undefined
    program = batch ? await getOrCreateDataflowProgram(ts, batch) : await createDataflowProgram(ts, [...(files ?? []).filter((item) => item.path !== path), { path, code: source }])
    file = program.getSourceFile(path)
  }
  if (!program || !file) return undefined
  const mountNode = opts.mountExpression
  if (mountNode && mountNode.getSourceFile() !== file) return undefined
  const entries = mountNode
    ? [{ name: opts.entryPoints?.[0] ?? "mount", node: mountNode, module: file, site: sourceSite(mountNode) }]
    : await locate(program, file, opts.entryPoints)
  return { program, entries, inputDigest: digestProgram(program) }
}

const inputType = async (context: RenderContext, component: Value): Promise<Type | undefined> => {
  if (component.tag === "memo") return await inputType(context, component.component)
  if (component.tag !== "function") return undefined
  const parameter = component.declaration.parameters[0]
  return parameter ? await context.program.checker.getTypeAtLocation(parameter) : undefined
}

const runEntry = async (ex: Execution, start: ReturnType<typeof initialState>, entry: RenderEntry): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  if (ts.isJsxElement(entry.node) || ts.isJsxSelfClosingElement(entry.node) || ts.isCallExpression(entry.node)) return await ex.evaluate(start, entry.node)
  if (ts.isVariableDeclaration(entry.node)) return await readModuleBinding(ex, start, entry.node)
  if (ts.isExportAssignment(entry.node)) return await ex.evaluate(start, entry.node.expression)
  if (functionNode(ex.ctx, entry.node)) {
    if (ts.isFunctionDeclaration(entry.node) && entry.node.name) return await readIdentifier(ex, start, entry.node.name)
    return [ex.function(start, entry.node)]
  }
  return [branch(start, opaque(entry.node, "The render entry could not be resolved."))]
}

// A successful host mount receives a container. The lookup itself belongs
// to the client bootstrap, outside the component being compared. Restrict
// that projection to immutable aliases of standard, literal DOM lookups.
const containerLookup = async (program: DataflowProgram, input: import("../../lang/ts").Expression) => {
  const { ts } = program
  let target = unwrapExpr(ts, input)
  const seen = new Set<Node>()
  while (ts.isIdentifier(target)) {
    const decl = (await program.symbolOf(target))?.valueDeclaration
    if (
      !decl ||
      seen.has(decl) ||
      !ts.isVariableDeclaration(decl) ||
      !ts.isIdentifier(decl.name) ||
      !decl.initializer ||
      !ts.isVariableDeclarationList(decl.parent) ||
      !(decl.parent.flags & ts.NodeFlags.Const) ||
      decl.getSourceFile() !== input.getSourceFile()
    )
      return
    seen.add(decl)
    target = unwrapExpr(ts, decl.initializer)
  }
  if (!ts.isCallExpression(target) || target.arguments.length !== 1 || !ts.isStringLiteral(target.arguments[0]!)) return
  const callee = target.expression
  if (
    !ts.isPropertyAccessExpression(callee) ||
    !ts.isIdentifier(callee.expression) ||
    callee.expression.text !== "document" ||
    (await program.symbolOf(callee.expression))?.declarations?.some((decl) => !decl.getSourceFile().isDeclarationFile)
  )
    return
  if (callee.name.text === "getElementById" || callee.name.text === "querySelector") return target
}

export const executeRender = async (context: RenderContext, entry: RenderEntry): Promise<readonly Branch<MountResult>[]> => {
  let lookup: Node | undefined
  const { ts } = context.program
  const inner = ts.isJsxElement(entry.node) || ts.isJsxSelfClosingElement(entry.node) || ts.isCallExpression(entry.node) ? entry.node : undefined
  let prefix = initialState(entry.module.fileName)
  if (inner) {
    let expr: Node = inner
    while (ts.isParenthesizedExpression(expr.parent)) expr = expr.parent
    const call = expr.parent
    const top =
      ts.isCallExpression(call) &&
      ((ts.isExpressionStatement(call.parent) && ts.isSourceFile(call.parent.parent)) ||
        (ts.isExportAssignment(call.parent) && ts.isSourceFile(call.parent.parent)) ||
        (ts.isVariableDeclaration(call.parent) &&
          ts.isVariableDeclarationList(call.parent.parent) &&
          call.parent.parent.declarations.length === 1 &&
          ts.isVariableStatement(call.parent.parent.parent) &&
          ts.isSourceFile(call.parent.parent.parent.parent)))
    if (!top) prefix = attachIssue(prefix, entry.site, "A nested renderer call requires its enclosing control flow and captured arguments.")
    else if (ts.isCallExpression(call)) {
      for (const arg of call.arguments) {
        if (arg === expr) break
        const pureRoot = await containerLookup(context.program, arg)
        if (pureRoot) lookup = pureRoot
        if (!ts.isIdentifier(arg) && !ts.isLiteralExpression(arg) && !pureRoot)
          prefix = attachIssue(prefix, sourceSite(arg), "A renderer argument before the JSX expression may mutate the render inputs.")
      }
    }
  }
  const ex = new Execution(lookup ? { ...context, containerLookup: lookup } : context)
  const loaded = await initializeModule(ex, prefix, entry.module, inner)
  return await flatMapAsync(await flatMapAsync(loaded, async (result) => (result.value.tag === "error" ? [result] : await runEntry(ex, result.state, entry))), async (root) => {
    if (root.value.tag !== "function" && root.value.tag !== "memo") {
      return await mount(ex, root.state, root.value, entry.node)
    }
    const type = await inputType(context, root.value)
    const input = type
      ? await materialize(context, root.state, { tag: "input", path: `${entry.name}.props`, type }, entry.node)
      : [branch(root.state, { tag: "object", ref: "input:props", fields: new Map() } as Value)]
    return await flatMapAsync(input, async (variant) => {
      const identity = allocate(context, variant.state, entry.node)
      // Invoke the root with its typed props object. JSX spreads its own concrete
      // prop records in the normal mount path, including imports and fragments.
      let target: Value = root.value
      while (target.tag === "memo") target = target.component
      return await flatMapAsync(await ex.invoke(identity.state, target, [variant.value], entry.node), async (value) => await mount(ex, value.state, value.value, entry.node))
    })
  })
}

export const entrySubject = (file: string, component: string): string => `${file}:${component}`
