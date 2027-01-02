import { flatMapAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { Expression, FunctionLikeDeclaration, Identifier, Node, SourceFile, Symbol, VariableDeclaration } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import type { Execution } from "./execute"
import {
  allocate,
  attachIssue,
  attachOrigin,
  branch,
  cap,
  globalFrame,
  isError,
  opaque,
  scalar,
  slot,
  sourceSite,
  UNDEFINED,
  type Branch,
  type Frame,
  type RenderContext,
  type RenderState,
  type Value,
} from "./render-ir"
import { literal } from "./terms"
import { executeStatements } from "./statements"

const BROWSER_GLOBALS = new Set(["window", "document", "navigator", "localStorage", "sessionStorage"])
const STANDARD_GLOBALS = new Set(["Date", "Math", "Intl", "performance", "crypto", "String", "Number", "Boolean", "Object", "Array", "JSON", "globalThis"])
const AMBIENT_REACT = new Set([
  "useEffect",
  "useLayoutEffect",
  "useInsertionEffect",
  "useImperativeHandle",
  "useMemo",
  "useCallback",
  "useState",
  "useRef",
  "useReducer",
  "useContext",
  "useId",
  "useSyncExternalStore",
])

export const functionNode = (ctx: Pick<RenderContext, "program">, node: Node): node is FunctionLikeDeclaration => {
  const { ts } = ctx.program
  return ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)
}

export const ownerFrame = (ctx: RenderContext, frame: Frame, declaration: Node): Frame | undefined => {
  let owner = declaration.parent
  while (owner && !functionNode(ctx, owner) && !ctx.program.ts.isSourceFile(owner)) owner = owner.parent
  if (!owner) return undefined
  if (ctx.program.ts.isSourceFile(owner)) return globalFrame(owner.fileName)
  for (let current: Frame | undefined = frame; current; current = current.caller) {
    if (current.fn === owner) return current
  }
  return undefined
}

export const bindingKey = async (ctx: RenderContext, frame: Frame, identifier: Identifier): Promise<string | undefined> => {
  const symbol = await ctx.program.symbolOf(identifier)
  const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  const owner = declaration && ownerFrame(ctx, frame, declaration)
  const id = await ctx.program.symbolId(identifier)
  return owner && id ? `${owner.id}:${id}` : undefined
}

const imported = async (ctx: Pick<RenderContext, "program">, ident: Identifier): Promise<{ readonly from: string; readonly name: string } | undefined> => {
  const { ts, checker } = ctx.program
  const declaration = (await checker.getSymbolAtLocation(ident))?.declarations?.[0]
  if (!declaration) return undefined
  const specifier = ts.isImportSpecifier(declaration)
    ? declaration.parent.parent.parent.moduleSpecifier
    : ts.isNamespaceImport(declaration) || ts.isImportClause(declaration)
      ? (ts.isNamespaceImport(declaration) ? declaration.parent.parent : declaration.parent).moduleSpecifier
      : undefined
  if (!specifier || !ts.isStringLiteral(specifier)) return undefined
  const name = ts.isImportSpecifier(declaration) ? (declaration.propertyName ?? declaration.name).text : "*"
  return { from: specifier.text, name }
}

export const reactImportName = async (ctx: Pick<RenderContext, "program">, ident: Identifier): Promise<string | undefined> => {
  const binding = await imported(ctx, ident)
  if (binding?.from === "react") return binding.name === "default" ? "*" : binding.name
  if (binding?.from === "react/jsx-runtime" || binding?.from === "react/jsx-dev-runtime") return binding.name
  if (ident.text === "React" && !(await ctx.program.symbolOf(ident))) return "*"
  return undefined
}

const isAmbient = (symbol: Symbol | undefined): boolean =>
  !symbol || (symbol.declarations?.every((decl) => decl.getSourceFile().fileName === "/__sp_dataflow_lib/lib.sp-dataflow.d.ts") ?? false)

const moduleFile = async (ex: Execution, specifier: Node): Promise<SourceFile | undefined> => {
  const { checker, ts } = ex.ctx.program
  return (await checker.getSymbolAtLocation(specifier))?.declarations?.find(ts.isSourceFile)
}

export const initializeModule = async (ex: Execution, state: RenderState, file: SourceFile, before?: Node): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  const visited = `module-status:${file.fileName}`
  if (state.slots.has(visited)) return [branch(state, UNDEFINED)]
  const frame = globalFrame(file.fileName)
  const start = slot({ ...state, frame, initializingModule: true }, visited, UNDEFINED)
  let paths = [branch(start, UNDEFINED)]
  for (const statement of file.statements) {
    if (!ts.isImportDeclaration(statement) && !ts.isExportDeclaration(statement)) continue
    const specifier = statement.moduleSpecifier
    if (!specifier || !ts.isStringLiteral(specifier)) continue
    if (ts.isImportDeclaration(statement) ? isTypeOnlyImport(statement.importClause) : statement.isTypeOnly) continue
    const linked = await moduleFile(ex, specifier)
    if (linked) {
      paths = cap(ex.ctx, statement, await flatMapAsync(paths, async (entry) => (isError(entry.value) ? [entry] : await initializeModule(ex, entry.state, linked))))
    } else if (ts.isImportDeclaration(statement) && !statement.importClause && !/\.(?:css|scss|sass|less)$/.test(specifier.text)) {
      paths = paths.map((entry) => branch(attachIssue(entry.state, sourceSite(statement), "A side-effect import could not be resolved."), entry.value))
    }
  }
  // A renderer evaluates its JSX argument at this program point. Later
  // module writes and the renderer invocation itself cannot affect that argument.
  const executable = file.statements.filter(
    (stmt) => (!before || stmt.end <= before.pos) && !ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt) && !ts.isExportAssignment(stmt)
  )
  return cap(
    ex.ctx,
    file,
    await flatMapAsync(paths, async (entry) => {
      const finish = (next: RenderState, value: Value) => branch({ ...next, frame: state.frame, initializingModule: state.initializingModule }, value)
      if (isError(entry.value)) return [finish(entry.state, entry.value)]
      return (await executeStatements(ex, entry.state, executable)).map((outcome) => {
        const { value } = outcome
        if (value.kind === "throw") return finish(outcome.state, value.value)
        if (value.kind === "return") {
          const stop = value.value
          const reason = stop.tag === "opaque" ? stop.issue.reason : "Unexpected module-level return."
          return finish(attachIssue(outcome.state, sourceSite(file), reason), UNDEFINED)
        }
        return finish(outcome.state, UNDEFINED)
      })
    })
  )
}

export const allocateFunction = (ex: Execution, state: RenderState, declaration: FunctionLikeDeclaration): Branch<Value> => {
  const closure = state.frame
  if (ex.ctx.program.ts.isFunctionDeclaration(declaration)) {
    return branch(state, { tag: "function", declaration, closure, ref: `${closure.fn ? ex.ctx.pass + ":" : ""}${closure.id}:${sourceSite(declaration).key}` })
  }
  const identity = allocate(ex.ctx, state, declaration)
  return branch(identity.state, { tag: "function", declaration, closure, ref: identity.value })
}

export const readModuleBinding = async (ex: Execution, state: RenderState, declaration: VariableDeclaration): Promise<Branch<Value>[]> => {
  const { ts } = ex.ctx.program
  if (
    !ts.isIdentifier(declaration.name) ||
    !declaration.initializer ||
    !ts.isVariableStatement(declaration.parent.parent) ||
    !ts.isSourceFile(declaration.parent.parent.parent) ||
    !(declaration.parent.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let))
  ) {
    return [branch(state, opaque(declaration, "Cannot establish this module binding's initial value."))]
  }
  const file = declaration.getSourceFile()
  const frame = globalFrame(file.fileName)
  const id = await bindingKey(ex.ctx, frame, declaration.name)
  if (!id) return [branch(state, opaque(declaration, "Cannot resolve the module binding."))]
  const known = state.slots.get(id)
  if (known) return [branch(state, known)]
  if (state.initializingModule) return [branch(state, { tag: "error", site: sourceSite(declaration), message: "A module binding was read before initialization." })]
  return (await initializeModule(ex, state, file)).map((entry) =>
    isError(entry.value) ? entry : branch(entry.state, entry.state.slots.get(id) ?? opaque(declaration, "The module binding did not initialize."))
  )
}

const browserGlobal = (ex: Execution, state: RenderState, name: string, at: Node, forTypeof: boolean): Branch<Value> => {
  const site = sourceSite(at)
  const next = attachOrigin(state, { ...site, label: name, kind: "browser", differing: true })
  if (ex.ctx.world === "csr") return branch(next, { tag: "builtin", name: `browser.${name}` })
  if (forTypeof) return branch(next, UNDEFINED)
  return branch(next, { tag: "error", site, message: `${name} is absent in the modeled server environment.` })
}

export const readIdentifier = async (ex: Execution, state: RenderState, ident: Identifier, forTypeof = false): Promise<Branch<Value>[]> => {
  const { ctx } = ex
  const { ts, checker, symbolOf } = ctx.program
  const symbol = await symbolOf(ident)
  const sourceImport = await imported(ctx, ident)
  const react = await reactImportName(ctx, ident)
  if (react) return [branch(state, { tag: "builtin", name: react === "*" ? "react" : `react.${react}` })]
  const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  const id = await bindingKey(ctx, state.frame, ident)
  if (declaration && sourceImport?.name === "*" && ts.isSourceFile(declaration)) {
    return [branch(state, { tag: "builtin", name: `module:${declaration.fileName}` })]
  }
  if (id && state.slots.has(id)) return [branch(state, state.slots.get(id)!)]
  if (declaration && !isAmbient(symbol)) {
    if (functionNode(ctx, declaration) && declaration.body) {
      const frame = ownerFrame(ctx, state.frame, declaration)
      if (frame) {
        const fn = allocateFunction(ex, { ...state, frame }, declaration)
        return [branch({ ...fn.state, frame: state.frame }, fn.value)]
      }
    }
    if (ts.isVariableDeclaration(declaration) && ts.isSourceFile(declaration.parent.parent.parent)) return await readModuleBinding(ex, state, declaration)
    if (ts.isNamespaceImport(declaration)) {
      const resolved = await checker.getSymbolAtLocation(ident)
      const target = resolved && (await checker.getAliasedSymbol(resolved)).declarations?.find(ts.isSourceFile)
      if (target) return [branch(state, { tag: "builtin", name: `module:${target.fileName}` })]
    }
    if (!sourceImport && !ts.isFunctionDeclaration(declaration)) return [branch(state, opaque(ident, `Binding ${ident.text} has no modeled runtime value.`))]
  }
  if (isAmbient(symbol)) {
    if (ident.text === "undefined") return [branch(state, UNDEFINED)]
    if (ident.text === "NaN" || ident.text === "Infinity") return [branch(state, scalar(literal(ident.text === "NaN" ? NaN : Infinity)))]
    if (BROWSER_GLOBALS.has(ident.text)) return [browserGlobal(ex, state, ident.text, ident, forTypeof)]
    if (STANDARD_GLOBALS.has(ident.text)) return [branch(state, { tag: "builtin", name: ident.text })]
    if (ident.text === "React") return [branch(state, { tag: "builtin", name: "react" })]
    if (AMBIENT_REACT.has(ident.text)) return [branch(state, { tag: "builtin", name: `react.${ident.text}` })]
    if (forTypeof) return [branch(state, UNDEFINED)]
  }
  return [branch(state, { tag: "builtin", name: `external:${sourceImport ? `${sourceImport.from}:${sourceImport.name}` : ident.text}` })]
}

export const readTypeofTarget = async (ex: Execution, state: RenderState, expression: Expression): Promise<Branch<Value>[]> => {
  const target = unwrapExpr(ex.ctx.program.ts, expression)
  return ex.ctx.program.ts.isIdentifier(target) ? await readIdentifier(ex, state, target, true) : await ex.evaluate(state, target)
}

export const browserProperty = (ex: Execution, state: RenderState, name: string, at: Node): Branch<Value> | undefined =>
  BROWSER_GLOBALS.has(name) ? browserGlobal(ex, state, name, at, true) : undefined

export const moduleMember = async (ex: Execution, state: RenderState, receiver: string, key: string, at: Node): Promise<Branch<Value>[]> => {
  const { ts, checker, program } = ex.ctx.program
  const file = program.getSourceFile(receiver.slice("module:".length))
  const module = file && (await checker.getSymbolAtLocation(file))
  const exported = module && (await checker.getExportsOfModule(module)).find((symbol) => symbol.name === key)
  const symbol = exported && exported.flags & ts.SymbolFlags.Alias ? await checker.getAliasedSymbol(exported) : exported
  const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if (decl && ts.isVariableDeclaration(decl)) return await readModuleBinding(ex, state, decl)
  if (decl && functionNode(ex.ctx, decl)) {
    const fn = allocateFunction(ex, { ...state, frame: globalFrame(decl.getSourceFile().fileName) }, decl)
    return [branch({ ...fn.state, frame: state.frame }, fn.value)]
  }
  return [branch(state, opaque(at, `Cannot resolve module export ${key}.`))]
}
