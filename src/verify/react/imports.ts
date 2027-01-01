import { isTypeOnlyImport } from "../../lang/ts/compat"
import { type TsNode, type TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { functionValue, heapAlloc, readName } from "./bindings"
import { executeStatements, limitPaths } from "./execute"
import { chain, done, fresh, gap, opaque, type Outcome, type RunState, type Runtime, type Value } from "./model"

export const moduleDefaultKey = (fileName: string): string => `module-default:${fileName}`
export const sourceModule = (program: DataflowProgram, fileName: string, specifier: string): TsSourceFile | undefined => program.resolveSourceFile(fileName, specifier)

export const initializeModule = async (rt: Runtime, s: RunState, file: TsSourceFile, projection?: import("./module-slice").ModuleSlice): Promise<readonly Outcome<void>[]> => {
  if (s.initializedModules.has(file.fileName)) return done(s, undefined)
  const { ts } = rt.program
  const before = s.phase
  s.phase = "module"
  s.initializedModules.add(file.fileName)
  let paths: readonly Outcome<void>[] = done(s, undefined)
  if (projection) {
    for (const target of projection.edges.get(file) ?? []) {
      paths = limitPaths(await chain(paths, async (a) => await initializeModule(rt, a, target, projection)), target)
    }
  } else
    for (const declaration of file.statements) {
      if (!ts.isImportDeclaration(declaration) && !ts.isExportDeclaration(declaration)) continue
      const module = declaration.moduleSpecifier
      if (module === undefined || !ts.isStringLiteralLike(module) || (ts.isImportDeclaration(declaration) && isTypeOnlyImport(declaration.importClause) === true)) continue
      const target = sourceModule(rt.program, file.fileName, module.text)
      if (target !== undefined) paths = limitPaths(await chain(paths, async (a) => await initializeModule(rt, a, target)), declaration)
    }
  return await chain(
    paths,
    async (a) =>
      await chain(await executeStatements(rt, a, rt.global, projection?.active.get(file) ?? file.statements), async (b) => {
        b.phase = before
        return done(b, undefined)
      })
  )
}

/** The source-only module host resolves imports against supplied project files. */
export const importReactModule = async (rt: Runtime, s: RunState, node: TsNode, arg: Value | undefined): Promise<readonly Outcome<Value>[]> => {
  const { ts, checker } = rt.program
  if (arg?.kind !== "literal" || typeof arg.value !== "string") {
    gap(s, node, "dynamic import module path is unresolved", "react/provider-key-composition")
    return done(s, opaque(s, node))
  }
  const file = sourceModule(rt.program, node.getSourceFile().fileName, arg.value)
  const mod = file === undefined ? undefined : await checker.getSymbolAtLocation(file)
  if (file === undefined || mod === undefined) {
    gap(s, node, `dynamic import ${arg.value} has no supplied module body`, "react/provider-key-composition")
    return done(s, opaque(s, node))
  }
  return await chain(await initializeModule(rt, s, file), async (a) => {
    const namespaceKey = `module-namespace:${file.fileName}`
    const prior = a.env.get(namespaceKey)
    if (prior !== undefined) return done(a, { kind: "promise", id: fresh(a, "module promise"), result: prior })
    const entries: [string, Value][] = []
    for (const exp of await checker.getExportsOfModule(mod)) {
      const name = exp.getName()
      const symbol = (exp.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(exp) : exp
      const decl = symbol.valueDeclaration ?? symbol.declarations?.[0]
      const defaultValue = name === "default" ? a.env.get(moduleDefaultKey(file.fileName)) : undefined
      if (defaultValue !== undefined) entries.push([name, defaultValue])
      else if (decl !== undefined && ts.isFunctionDeclaration(decl)) entries.push([name, functionValue(a, decl, rt.global, `import:${file.fileName}:${name}`)])
      else if (decl !== undefined && ts.isVariableDeclaration(decl) && ts.isIdentifier(decl.name)) entries.push([name, await readName(rt, a, rt.global, decl.name)])
    }
    const obj = heapAlloc(a, "object", entries)
    a.env.set(namespaceKey, obj)
    return done(a, { kind: "promise", id: fresh(a, "module promise"), result: obj })
  })
}
