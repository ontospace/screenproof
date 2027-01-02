import { forEachAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { BindingName, Declaration, Expression, FunctionLikeDeclaration, Node, Symbol } from "../../lang/ts"
import { unwrapExpr, type TsModule } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { checked, Environment, FocusUnsupported, frozenRecords, is, isArray, record, unknown, type Closure, type PackageValue, type Runtime, type Value } from "./runtime"

export const isFunction = (ts: TsModule, node: Node): node is FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)

const packageOfDeclaration = (program: DataflowProgram, decl: Declaration): PackageValue | undefined => {
  const { ts } = program
  if (ts.isImportSpecifier(decl)) {
    const clause = decl.parent.parent
    const spec = clause.parent.moduleSpecifier
    if (!decl.isTypeOnly && !isTypeOnlyImport(clause) && ts.isStringLiteral(spec)) return { kind: "package", from: spec.text, names: [(decl.propertyName ?? decl.name).text] }
  }
  if (ts.isNamespaceImport(decl) || ts.isImportClause(decl)) {
    const clause = ts.isNamespaceImport(decl) ? decl.parent : decl
    const spec = clause.parent.moduleSpecifier
    if (!isTypeOnlyImport(clause) && ts.isStringLiteral(spec)) {
      return { kind: "package", from: spec.text, names: ts.isNamespaceImport(decl) ? [] : ["default"] }
    }
  }
  if (ts.isExportSpecifier(decl)) {
    const statement = decl.parent.parent
    const spec = statement.moduleSpecifier
    if (!decl.isTypeOnly && !statement.isTypeOnly && spec && ts.isStringLiteral(spec)) return { kind: "package", from: spec.text, names: [(decl.propertyName ?? decl.name).text] }
  }
  return undefined
}

export const imported = async (program: DataflowProgram, node: Node): Promise<PackageValue | undefined> => {
  const { ts, checker } = program
  let symbol = await checker.getSymbolAtLocation(node)
  const seen = new Set<Symbol>()
  let fallback: PackageValue | undefined
  while (symbol && !seen.has(symbol)) {
    seen.add(symbol)
    const declaration = symbol.declarations?.[0]
    const next = declaration && packageOfDeclaration(program, declaration)
    if (next) fallback = next
    if (!declaration || (symbol.flags & ts.SymbolFlags.Alias) === 0) break
    symbol = await checker.getImmediateAliasedSymbol(symbol)
  }
  return fallback
}

export const callable = async (program: DataflowProgram, node: Node): Promise<FunctionLikeDeclaration | undefined> => {
  const { ts } = program
  const symbol = await program.symbolOf(node)
  const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if (!declaration) return undefined
  if (isFunction(ts, declaration) && declaration.body) return declaration
  if (ts.isVariableDeclaration(declaration) && declaration.initializer && (declaration.parent.flags & ts.NodeFlags.Const) !== 0) {
    const init = unwrapExpr(ts, declaration.initializer)
    if (isFunction(ts, init) && init.body) return init
  }
  return undefined
}

export const identifier = async (rt: Runtime, node: Node, env: Environment): Promise<Value> => {
  const { ts, checker } = rt.program
  const symbol =
    ts.isIdentifier(node) && ts.isShorthandPropertyAssignment(node.parent) ? await checker.getShorthandAssignmentValueSymbol(node.parent) : await rt.program.symbolOf(node)
  const raw = await checker.getSymbolAtLocation(node)
  const owner = symbol && env.owner(symbol)
  if (symbol && owner) return owner.values.get(symbol)
  const rawOwner = raw && env.owner(raw)
  if (raw && rawOwner) return rawOwner.values.get(raw)
  if (symbol && rt.globals.has(symbol)) return rt.globals.get(symbol)
  const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  const local = declaration && declaration.getSourceFile().fileName !== "/__sp_dataflow_lib/lib.sp-dataflow.d.ts"
  if (local && ts.isSourceFile(declaration)) return { kind: "package", from: `local:${declaration.fileName}`, names: [] }
  if (local && isFunction(ts, declaration) && declaration.body) {
    const module = ts.isSourceFile(declaration.parent)
    const fn = makeClosure(declaration, module ? new Environment() : env)
    if (module && symbol) rt.globals.set(symbol, fn)
    return fn
  }
  if (local && symbol) {
    const direct = ts.isVariableDeclaration(declaration) ? declaration : undefined
    const destructure = ts.isBindingElement(declaration) && ts.isVariableDeclaration(declaration.parent.parent) ? declaration.parent.parent : undefined
    const binding = direct ?? destructure
    if (binding && ts.isVariableStatement(binding.parent.parent) && ts.isSourceFile(binding.parent.parent.parent)) {
      if (rt.phase === "module") throw new FocusUnsupported(node, "A module binding is read before its initializer on this focus path.")
      if (!binding.initializer || (binding.parent.flags & ts.NodeFlags.Const) === 0) return unknown("A mutable module binding can affect the focus flow.")
      if (rt.initializing.has(symbol)) return unknown("A recursive module initializer can affect the focus flow.")
      rt.initializing.add(symbol)
      try {
        const moduleEnv = new Environment()
        const value = await rt.evaluate(binding.initializer, moduleEnv)
        if (destructure) {
          await bind(rt, binding.name, value, moduleEnv)
          for (const [key, part] of moduleEnv.values) rt.globals.set(key, part)
        } else rt.globals.set(symbol, value)
        return rt.globals.get(symbol)
      } finally {
        rt.initializing.delete(symbol)
      }
    }
  }
  const imp = await imported(rt.program, node)
  if (imp) return imp
  const name = ts.isIdentifier(node) ? node.text : node.getText()
  if (!local) {
    if (name === "undefined") return undefined
    if (name === "NaN") return Number.NaN
    if (name === "Infinity") return Infinity
    if (
      name === "document" ||
      name === "window" ||
      name === "Array" ||
      name === "Object" ||
      name === "Boolean" ||
      name === "Number" ||
      name === "String" ||
      name === "console" ||
      name === "queueMicrotask"
    ) {
      return { kind: "package", from: "global", names: [name] }
    }
  }
  return unknown(`The value of '${name}' is unavailable for focus analysis.`)
}

export const moduleMember = async (rt: Runtime, receiver: PackageValue, key: string, at: Node): Promise<Value> => {
  const { checker, ts, program } = rt.program
  if (!receiver.from.startsWith("local:")) return { ...receiver, names: [...receiver.names, key] }
  const source = program.getSourceFile(receiver.from.slice("local:".length))
  const module = source && (await checker.getSymbolAtLocation(source))
  const entry = module && (await checker.getExportsOfModule(module)).find((candidate) => candidate.name === key)
  const original = entry && (entry.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(entry) : entry
  const declaration = original?.valueDeclaration ?? original?.declarations?.[0]
  if (
    declaration &&
    (isFunction(ts, declaration) || ts.isVariableDeclaration(declaration) || ts.isBindingElement(declaration)) &&
    declaration.name &&
    ts.isIdentifier(declaration.name)
  ) {
    return await identifier(rt, declaration.name, new Environment())
  }
  if (entry)
    for (const alias of entry.declarations ?? []) {
      const imp = packageOfDeclaration(rt.program, alias)
      if (imp) return imp
    }
  throw new FocusUnsupported(at, `Cannot resolve module export '${key}'.`)
}

export const bind = async (rt: Runtime, name: BindingName, value: Value, env: Environment): Promise<void> => {
  const { ts } = rt.program
  if (ts.isIdentifier(name)) {
    const symbol = await rt.program.symbolOf(name)
    if (!symbol) throw new FocusUnsupported(name, "Cannot resolve a focus binding.")
    env.values.set(symbol, value)
    return
  }
  if (ts.isArrayBindingPattern(name)) {
    if (!isArray(value)) {
      if (is(value, "unknown")) {
        for (const element of name.elements) if (!ts.isOmittedExpression(element)) await bind(rt, element.name!, value, env)
        return
      }
      throw new FocusUnsupported(name, "Can only destructure known iterable values in a focus path.")
    }
    await forEachAsync(name.elements, async (element, i) => {
      if (ts.isOmittedExpression(element)) return
      const part = element.dotDotDotToken ? value.slice(i) : value[i]
      await bind(rt, element.name!, part === undefined && element.initializer ? await rt.evaluate(element.initializer, env) : part, env)
    })
    return
  }
  const used = new Set<string>()
  for (const element of name.elements) {
    const keyNode = element.propertyName ?? element.name!
    if (element.dotDotDotToken) {
      const rest = is(value, "record")
        ? record(new Map([...value.fields].filter(([key]) => !used.has(key))))
        : unknown("Cannot determine object rest properties in this focus path.")
      await bind(rt, element.name!, rest, env)
      continue
    }
    const key = ts.isIdentifier(keyNode) || ts.isStringLiteral(keyNode) || ts.isNumericLiteral(keyNode) ? keyNode.text : undefined
    if (key === undefined) throw new FocusUnsupported(element, "Computed binding is outside the focus model.")
    used.add(key)
    const part = await rt.member(value, key, element)
    await bind(rt, element.name!, part === undefined && element.initializer ? await rt.evaluate(element.initializer, env) : part, env)
  }
}

export const assign = async (rt: Runtime, left: Expression, value: Value, env: Environment): Promise<Value> => {
  const { ts } = rt.program
  const target = unwrapExpr(ts, left)
  if (ts.isIdentifier(target)) {
    const symbol = await rt.program.symbolOf(target)
    const owner = symbol && env.owner(symbol)
    if (!symbol) throw new FocusUnsupported(target, "Cannot resolve an assignment in this focus path.")
    const module = rt.phase === "module" && rt.globals.has(symbol)
    if (!module && (!owner || owner.frame !== env.frame)) throw new FocusUnsupported(target, "An assignment changes a captured or external binding.")
    const declaration = symbol.valueDeclaration
    if (declaration && ts.isVariableDeclaration(declaration) && (declaration.parent.flags & ts.NodeFlags.Const) !== 0)
      throw new FocusUnsupported(target, "An assignment targets a const binding on this focus path.")
    if (module) rt.globals.set(symbol, value)
    if (owner) owner.values.set(symbol, value)
    return value
  }
  if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
    const receiver = checked(await rt.evaluate(target.expression, env), target)
    const name = ts.isPropertyAccessExpression(target) ? target.name.text : await rt.evaluate(target.argumentExpression, env)
    if (
      rt.phase === "module" &&
      is(receiver, "record") &&
      !frozenRecords.has(receiver) &&
      receiver.fields instanceof Map &&
      (typeof name === "string" || typeof name === "number")
    ) {
      receiver.fields.set(String(name), value)
      return value
    }
    if (is(receiver, "ref") && name === "current" && rt.phase !== "render") {
      if (value === null || typeof value !== "object" || is(value, "host")) {
        rt.state.refs.set(receiver.id, value as import("./runtime").Stored)
        return value
      }
    }
  }
  throw new FocusUnsupported(target, "Cannot model this write on a focus path.")
}

export const makeClosure = (fn: FunctionLikeDeclaration, env: Environment): Closure => ({ kind: "closure", fn, env })
