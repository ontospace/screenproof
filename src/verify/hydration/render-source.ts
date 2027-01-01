import type { Node, SourceFile, Type } from "typescript"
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
  readonly mountExpression?: import("typescript").JsxElement | import("typescript").JsxSelfClosingElement | import("typescript").CallExpression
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

const renderCandidate = (program: DataflowProgram, root: Node): boolean => {
  const { ts } = program
  const seen = new Set<Node>()
  const inReactType = (node: Node): boolean => {
    if (!ts.isTypeReferenceNode(node)) return false
    const type = node.typeName
    const name = ts.isIdentifier(type)
      ? reactImportName({ program }, type)
      : ts.isIdentifier(type.left) && reactImportName({ program }, type.left) === "*"
        ? type.right.text
        : undefined
    return name !== undefined && ["FC", "FunctionComponent", "ComponentType", "JSXElementConstructor", "ReactElement", "ReactNode"].includes(name)
  }
  const check = (node: Node): boolean => {
    if (seen.has(node) || seen.size > 3000) return false
    seen.add(node)
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node) || ts.isJsxFragment(node) || inReactType(node)) return true
    if (functionNode({ program }, node)) {
      if (node.type && inReactType(node.type)) return true
      return node.body ? check(node.body) : false
    }
    if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node)) {
      const symbol = program.symbolOf(ts.isIdentifier(node) ? node : node.name)
      const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
      if (declaration && (ts.isVariableDeclaration(declaration) || functionNode({ program }, declaration)) && check(declaration)) return true
      if (ts.isIdentifier(node)) return false
    }
    if (ts.isCallExpression(node)) {
      const callee = unwrapExpr(ts, node.expression)
      const name = ts.isIdentifier(callee)
        ? reactImportName({ program }, callee)
        : ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && reactImportName({ program }, callee.expression) === "*"
          ? callee.name.text
          : undefined
      if (name && JSX_FACTORIES.has(name)) return true
      if (name && NON_RENDER_RETURNS.has(name)) return false
    }
    return ts.forEachChild(node, (child) => check(child) || undefined) === true
  }
  return check(root)
}

const locate = (program: DataflowProgram, source: SourceFile, names: readonly string[] | undefined): RenderEntry[] => {
  const { ts, checker } = program
  const module = checker.getSymbolAtLocation(source)
  const exports = module ? checker.getExportsOfModule(module) : []
  const candidates: RenderEntry[] = []
  const wanted = new Set(names)
  const add = (name: string, declaration: Node): void => {
    if (names ? !wanted.has(name) : !/^(?:[A-Z]|default$)/.test(name) || !renderCandidate(program, declaration)) return
    if (candidates.some((entry) => entry.node === declaration && entry.name === name)) return
    candidates.push({ name, node: declaration, module: source, site: sourceSite(declaration) })
  }
  for (const exported of exports) {
    const resolved = (exported.flags & ts.SymbolFlags.Alias) !== 0 ? checker.getAliasedSymbol(exported) : exported
    const declaration = resolved.valueDeclaration ?? resolved.declarations?.[0]
    if (declaration && (functionNode({ program }, declaration) || ts.isVariableDeclaration(declaration) || ts.isExportAssignment(declaration))) add(exported.name, declaration)
  }
  if (!exports.length || names) {
    for (const statement of source.statements) {
      if (ts.isFunctionDeclaration(statement) && statement.name && statement.body) add(statement.name.text, statement)
      if (!ts.isVariableStatement(statement)) continue
      for (const declaration of statement.declarationList.declarations) {
        if (ts.isIdentifier(declaration.name) && declaration.initializer) add(declaration.name.text, declaration)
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
    program = batch ? getOrCreateDataflowProgram(ts, batch) : createDataflowProgram(ts, [...(files ?? []).filter((item) => item.path !== path), { path, code: source }])
    file = program.getSourceFile(path)
  }
  if (!program || !file) return undefined
  const mountNode = opts.mountExpression
  if (mountNode && mountNode.getSourceFile() !== file) return undefined
  const entries = mountNode ? [{ name: opts.entryPoints?.[0] ?? "mount", node: mountNode, module: file, site: sourceSite(mountNode) }] : locate(program, file, opts.entryPoints)
  return { program, entries, inputDigest: digestProgram(program) }
}

const inputType = (context: RenderContext, component: Value): Type | undefined => {
  if (component.tag === "memo") return inputType(context, component.component)
  if (component.tag !== "function") return undefined
  const parameter = component.declaration.parameters[0]
  return parameter ? context.program.checker.getTypeAtLocation(parameter) : undefined
}

const runEntry = (ex: Execution, start: ReturnType<typeof initialState>, entry: RenderEntry): Branch<Value>[] => {
  const { ts } = ex.ctx.program
  if (ts.isJsxElement(entry.node) || ts.isJsxSelfClosingElement(entry.node) || ts.isCallExpression(entry.node)) return ex.evaluate(start, entry.node)
  if (ts.isVariableDeclaration(entry.node)) return readModuleBinding(ex, start, entry.node)
  if (ts.isExportAssignment(entry.node)) return ex.evaluate(start, entry.node.expression)
  if (functionNode(ex.ctx, entry.node)) {
    if (ts.isFunctionDeclaration(entry.node) && entry.node.name) return readIdentifier(ex, start, entry.node.name)
    return [ex.function(start, entry.node)]
  }
  return [branch(start, opaque(entry.node, "The render entry could not be resolved."))]
}

// A successful host mount receives a container. The lookup itself belongs
// to the client bootstrap, outside the component being compared. Restrict
// that projection to immutable aliases of standard, literal DOM lookups.
const containerLookup = (program: DataflowProgram, input: import("typescript").Expression) => {
  const { ts } = program
  let target = unwrapExpr(ts, input)
  const seen = new Set<Node>()
  while (ts.isIdentifier(target)) {
    const decl = program.symbolOf(target)?.valueDeclaration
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
    program.symbolOf(callee.expression)?.declarations?.some((decl) => !decl.getSourceFile().isDeclarationFile)
  )
    return
  if (callee.name.text === "getElementById" || callee.name.text === "querySelector") return target
}

export const executeRender = (context: RenderContext, entry: RenderEntry): readonly Branch<MountResult>[] => {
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
        const pureRoot = containerLookup(context.program, arg)
        if (pureRoot) lookup = pureRoot
        if (!ts.isIdentifier(arg) && !ts.isLiteralExpression(arg) && !pureRoot)
          prefix = attachIssue(prefix, sourceSite(arg), "A renderer argument before the JSX expression may mutate the render inputs.")
      }
    }
  }
  const ex = new Execution(lookup ? { ...context, containerLookup: lookup } : context)
  const loaded = initializeModule(ex, prefix, entry.module, inner)
  return loaded
    .flatMap((result) => (result.value.tag === "error" ? [result] : runEntry(ex, result.state, entry)))
    .flatMap((root) => {
      if (root.value.tag !== "function" && root.value.tag !== "memo") {
        return mount(ex, root.state, root.value, entry.node)
      }
      const type = inputType(context, root.value)
      const input = type
        ? materialize(context, root.state, { tag: "input", path: `${entry.name}.props`, type }, entry.node)
        : [branch(root.state, { tag: "object", ref: "input:props", fields: new Map() } as Value)]
      return input.flatMap((variant) => {
        const identity = allocate(context, variant.state, entry.node)
        // Invoke the root with its typed props object. JSX spreads its own concrete
        // prop records in the normal mount path, including imports and fragments.
        let target: Value = root.value
        while (target.tag === "memo") target = target.component
        return ex.invoke(identity.state, target, [variant.value], entry.node).flatMap((value) => mount(ex, value.state, value.value, entry.node))
      })
    })
}

export const entrySubject = (file: string, component: string): string => `${file}:${component}`
