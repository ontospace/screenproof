import { isTypeOnlyImport } from "../lang/ts/compat"
import type * as ts from "../lang/ts"
import { SYNTHETIC_LIB_PATH } from "../verify/ts-dataflow/lib-source"

import { allocate, hasKind, opaque, type Adapter, type Context, type Env, type State, type Value } from "./i18n-model"

const TRANSLATION_PACKAGES = new Set(["i18next", "react-i18next", "react-intl", "next-intl", "next-intl/server"])

export const translationPackage = (name: string): boolean => TRANSLATION_PACKAGES.has(name)

export const packageBinding = (packageName: string, name?: string): Value =>
  packageName === "i18next" && name === "t"
    ? { kind: "translator", api: "i18next", namespaces: [], prefix: "" }
    : translationPackage(packageName) || packageName === "react" || packageName === "react/jsx-runtime"
      ? { kind: "adapter", packageName, ...(name === undefined || name === "default" || name === "export=" ? {} : { name }) }
      : opaque(`unmodeled import "${name ?? "*"}" from "${packageName}"`, /(?:^|[/@])(?:i18n|localization|translations?)(?:$|\/)/i.test(packageName))

const moduleMember = async (ctx: Context, symbol: ts.Symbol, name: string): Promise<ts.Symbol | undefined> =>
  (await ctx.execution.program.checker.getExportsOfModule(symbol)).find((item) => item.getName() === name)

const importFrom = async (ctx: Context, state: State, specifier: ts.Expression, name: string | undefined, seen: ReadonlySet<ts.Symbol>): Promise<Value> => {
  const { ts: api, checker } = ctx.execution.program
  if (!api.isStringLiteralLike(specifier)) return opaque("nonliteral module specifier")
  if (translationPackage(specifier.text)) return packageBinding(specifier.text, name)
  const source = await checker.getSymbolAtLocation(specifier)
  if (source) {
    if (name === undefined) return { kind: "module", symbol: source }
    const member = await moduleMember(ctx, source, name)
    if (member) return await readSymbol(ctx, state, member, seen)
    return opaque(`module "${specifier.text}" has no resolved export "${name}"`)
  }
  return packageBinding(specifier.text, name)
}

export const allocateBinding = (ctx: Context, symbol: ts.Symbol, preferredEnv = ctx.env): number => {
  const existing = preferredEnv.cells.get(symbol)
  if (existing !== undefined) return existing
  const id = ctx.execution.nextId++
  preferredEnv.cells.set(symbol, id)
  return id
}

export const bindingCell = (ctx: Context, symbol: ts.Symbol): number | undefined => {
  let env: Env | undefined = ctx.env
  while (env) {
    const cell = env.cells.get(symbol)
    if (cell !== undefined) return cell
    env = env.parent
  }
  const decl = symbol.valueDeclaration ?? symbol.declarations?.[0]
  return decl ? ctx.execution.modules.get(decl.getSourceFile())?.cells.get(symbol) : undefined
}

export const nearestFunction = (env: Env): Env => {
  let scope = env
  while (!scope.isFunction && scope.parent) scope = scope.parent
  return scope
}

export const resolveIdentifier = async (ctx: Context, node: ts.Identifier): Promise<ts.Symbol | undefined> => {
  const { ts: api, checker } = ctx.execution.program
  return api.isShorthandPropertyAssignment(node.parent) && node.parent.name === node
    ? await checker.getShorthandAssignmentValueSymbol(node.parent)
    : await checker.getSymbolAtLocation(node)
}

const inheritedRuntimeName = (ctx: Context, name: string): Value => {
  if (name === "undefined") return undefined
  if (name === "NaN") return Number.NaN
  if (name === "Infinity") return Number.POSITIVE_INFINITY
  if (
    name === "String" ||
    name === "Number" ||
    name === "Boolean" ||
    name === "Array" ||
    name === "Object" ||
    name === "Promise" ||
    name === "require" ||
    name === "Set" ||
    name === "Math"
  ) {
    return { kind: "adapter", packageName: "standard", name }
  }
  if (ctx.execution.legacy) {
    const ambient = ambientTranslation(name)
    if (ambient) return ambient
  }
  return opaque(`unresolved binding "${name}"`, name === "t" || name === "i18n" || name === "i18next" || name === "intl")
}

const ambientTranslation = (name: string): Adapter | undefined => {
  if (name === "t") return { kind: "adapter", packageName: "ambient", name: "t" }
  if (name === "i18n" || name === "i18next") return { kind: "adapter", packageName: "ambient", name: "i18next" }
  if (name === "intl") return { kind: "adapter", packageName: "ambient", name: "intl" }
  return undefined
}

export const readIdentifier = async (ctx: Context, state: State, node: ts.Identifier): Promise<Value> => {
  const symbol = await resolveIdentifier(ctx, node)
  return symbol ? await readSymbol(ctx, state, symbol) : inheritedRuntimeName(ctx, node.text)
}

export const attributeOfModule = async (ctx: Context, state: State, namespace: ts.Symbol, name: string): Promise<Value> => {
  const member = await moduleMember(ctx, namespace, name)
  return member ? await readSymbol(ctx, state, member) : opaque(`unresolved module export "${name}"`)
}

export const readSymbol = async (ctx: Context, state: State, symbol: ts.Symbol, seen: ReadonlySet<ts.Symbol> = new Set()): Promise<Value> => {
  if (seen.has(symbol)) return opaque(`cyclic binding "${symbol.getName()}"`)
  const { ts: api, checker } = ctx.execution.program
  const decl = symbol.valueDeclaration ?? symbol.declarations?.[0]
  const next = new Set([...seen, symbol])
  if (decl) {
    if (api.isImportSpecifier(decl)) {
      if (decl.isTypeOnly || isTypeOnlyImport(decl.parent.parent)) return opaque("translation binding is type-only", true)
      return await importFrom(ctx, state, decl.parent.parent.parent.moduleSpecifier, (decl.propertyName ?? decl.name).text, next)
    }
    if (api.isImportClause(decl)) {
      return isTypeOnlyImport(decl) ? opaque("translation binding is type-only", true) : await importFrom(ctx, state, decl.parent.moduleSpecifier, "default", next)
    }
    if (api.isNamespaceImport(decl)) return await importFrom(ctx, state, decl.parent.parent.moduleSpecifier, undefined, next)
    if (api.isNamespaceExport(decl) && decl.parent.moduleSpecifier) return await importFrom(ctx, state, decl.parent.moduleSpecifier, undefined, next)
    if (api.isExportSpecifier(decl)) {
      if (decl.parent.parent.moduleSpecifier) return await importFrom(ctx, state, decl.parent.parent.moduleSpecifier, (decl.propertyName ?? decl.name).text, next)
      const local = await checker.getExportSpecifierLocalTargetSymbol(decl)
      if (local && local !== symbol) return await readSymbol(ctx, state, local, next)
    }
    if (decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH) return inheritedRuntimeName(ctx, symbol.getName())
    if ((api.getCombinedModifierFlags(decl as ts.Declaration) & api.ModifierFlags.Ambient) !== 0 || decl.getSourceFile().isDeclarationFile) {
      const ambient = ambientTranslation(symbol.getName())
      if (ambient) return ambient
    }
    if (ctx.execution.legacy && api.isParameter(decl)) {
      const ambient = ambientTranslation(symbol.getName())
      const existing = bindingCell(ctx, symbol)
      if (ambient && (existing === undefined || !state.cells.has(existing) || state.cells.get(existing) === undefined)) return ambient
    }
  }
  const cell = bindingCell(ctx, symbol)
  if (cell !== undefined && state.cells.has(cell)) {
    const value = state.cells.get(cell)
    const suspended = ctx.asyncFrame === undefined ? undefined : state.firstAwaits.get(ctx.asyncFrame)
    if (suspended?.cells.has(cell) && ctx.asyncEnv) {
      let local = false
      for (let env: Env | undefined = ctx.env; env && env !== ctx.asyncEnv.parent; env = env.parent) {
        if (env.cells.get(symbol) === cell) local = true
      }
      const immutable = decl && api.isVariableDeclaration(decl) && api.isVariableDeclarationList(decl.parent) && (decl.parent.flags & api.NodeFlags.Const) !== 0
      if (!local && ((!immutable && decl && api.isVariableDeclaration(decl)) || hasKind(value, "ref"))) {
        return opaque(`shared binding "${symbol.getName()}" may change across async suspension`, hasKind(value, "ref") || hasKind(value, "translator") || hasKind(value, "adapter"))
      }
    }
    return value
  }
  if ((symbol.flags & api.SymbolFlags.Alias) !== 0) {
    const target = await checker.getAliasedSymbol(symbol)
    if (target && target !== symbol && target.getName() !== "unknown") return await readSymbol(ctx, state, target, next)
  }
  if (decl && api.isFunctionDeclaration(decl) && !decl.body) return opaque(`external function "${symbol.getName()}"`)
  const constant = decl && api.isEnumMember(decl) ? await checker.getConstantValue(decl) : undefined
  if (constant !== undefined) return constant
  return opaque(`binding "${symbol.getName()}" has no reachable definition`)
}

export const legacyParameter = (ctx: Context, parameter: ts.ParameterDeclaration): Value | undefined => {
  const { ts: api } = ctx.execution.program
  if (!ctx.execution.legacy) return undefined
  if (api.isIdentifier(parameter.name)) return ambientTranslation(parameter.name.text)
  return undefined
}

export const legacyProperty = (ctx: Context, name: string): Value | undefined => (ctx.execution.legacy ? ambientTranslation(name) : undefined)

export const makeEnum = async (ctx: Context, state: State, declaration: ts.EnumDeclaration): Promise<Value> => {
  const { ts: api, checker } = ctx.execution.program
  const fields = new Map<string, Value>()
  for (const member of declaration.members) {
    if (!api.isIdentifier(member.name) && !api.isStringLiteralLike(member.name) && !api.isNumericLiteral(member.name)) return opaque("enum has a dynamic member name")
    const value = await checker.getConstantValue(member)
    if (value === undefined) return opaque("enum has a computed runtime value")
    fields.set(member.name.text, value)
    if (typeof value === "number") fields.set(String(value), member.name.text)
  }
  return allocate(ctx, state, fields)
}
