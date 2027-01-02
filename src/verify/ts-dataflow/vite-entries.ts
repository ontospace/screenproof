// Extract a *declared build-input mapping*, never execute a Vite config.
// The source transfer is conditional on the build preserving this module's
// behavior. Neither a path pattern nor a declaration file supplies a body.
import { join } from "node:path/posix"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import { getCachedAst, type SharedAstCache, type TsExpression, type TsModule } from "../ast-utils"

const data = (ts: TsModule, node?: TsExpression) => {
  if (!node || !ts.isObjectLiteralExpression(node)) return
  const fields = new Map<string, TsExpression>()
  for (const p of node.properties) {
    if (!ts.isPropertyAssignment(p) || (!ts.isIdentifier(p.name) && !ts.isStringLiteralLike(p.name)) || fields.has(p.name.text)) return
    fields.set(p.name.text, p.initializer)
  }
  return fields
}
const fileName = (ts: TsModule, fn: TsExpression | undefined, key: string) => {
  if (!fn) return
  if (ts.isStringLiteralLike(fn)) return fn.text
  if (!ts.isArrowFunction(fn) || fn.parameters.length !== 2 || !ts.isExpression(fn.body) || fn.modifiers?.length) return
  const args = new Map<string, string>()
  for (const [i, p] of fn.parameters.entries()) {
    if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken || args.has(p.name.text)) return
    args.set(p.name.text, i ? key : "es")
  }
  const evalText = (e: TsExpression): string | undefined => {
    if (ts.isStringLiteralLike(e)) return e.text
    if (ts.isIdentifier(e)) return args.get(e.text)
    if (ts.isTemplateExpression(e)) {
      let value = e.head.text
      for (const s of e.templateSpans) {
        const fragment = evalText(s.expression)
        if (fragment === undefined) return
        value += fragment + s.literal.text
      }
      return value
    }
    if (ts.isConditionalExpression(e) && ts.isBinaryExpression(e.condition) && e.condition.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken) {
      const left = evalText(e.condition.left),
        right = evalText(e.condition.right)
      if (left !== undefined && right !== undefined) return evalText(left === right ? e.whenTrue : e.whenFalse)
    }
  }
  return evalText(fn.body)
}
const child = (value: string) => !!value && value.split("/").every((name) => name !== ".." && !!name && !name.includes("\\") && name !== "node_modules")
export const viteEntries = async (ts: TsModule, dir: string, source: ReadonlyMap<string, string>, cache?: SharedAstCache) => {
  const found = ["ts", "mts", "js", "mjs", "cts", "cjs"].map((ext) => join(dir, "vite.config." + ext)).filter((path) => source.has(path))
  if (found.length !== 1) return
  const path = found[0]!
  const sf = await getCachedAst(ts, cache, path, source.get(path)!)
  if (ts.syntaxErrorsOf(sf).length) return
  let exported: TsExpression | undefined
  const imports = new Map<string, string>()
  for (const stmt of sf.statements) {
    if (ts.isExportAssignment(stmt) && !stmt.isExportEquals && !exported) {
      exported = stmt.expression
      continue
    }
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteralLike(stmt.moduleSpecifier) || isTypeOnlyImport(stmt.importClause) || stmt.importClause?.name) return
    const names = stmt.importClause?.namedBindings
    if (!names || !ts.isNamedImports(names)) return
    for (const item of names.elements) {
      const local = item.name.text
      if (item.isTypeOnly || imports.has(local) || local === "__dirname") return
      imports.set(local, stmt.moduleSpecifier.text + "#" + (item.propertyName ?? item.name).text)
    }
  }
  if (!exported) return
  if (ts.isCallExpression(exported)) {
    if (!ts.isIdentifier(exported.expression) || exported.arguments.length !== 1) return
    const callee = imports.get(exported.expression.text)
    if (callee !== "vite#defineConfig" && callee !== "vitest/config#defineConfig") return
    exported = exported.arguments[0]
  }
  const config = data(ts, exported)
  const build = data(ts, config?.get("build")),
    lib = data(ts, build?.get("lib"))
  if (config?.has("plugins") || config?.has("root") || build?.has("rollupOptions") || build?.has("rolldownOptions")) return
  const out = build?.get("outDir"),
    formats = lib?.get("formats"),
    entries = data(ts, lib?.get("entry"))
  if (
    !entries ||
    !out ||
    !ts.isStringLiteralLike(out) ||
    !child(out.text) ||
    !formats ||
    !ts.isArrayLiteralExpression(formats) ||
    !formats.elements.some((x) => ts.isStringLiteralLike(x) && x.text === "es")
  )
    return
  const outputs = new Map<string, string>()
  for (const [key, e] of entries) {
    if (!ts.isCallExpression(e) || !ts.isIdentifier(e.expression) || e.arguments.length !== 2) return
    const call = imports.get(e.expression.text)
    if (call !== "node:path#resolve" && call !== "path#resolve") return
    const [root, file] = e.arguments
    if (!root || !ts.isIdentifier(root) || root.text !== "__dirname" || !file || !ts.isStringLiteralLike(file) || !child(file.text)) return
    const name = fileName(ts, lib?.get("fileName"), key)
    if (!name || !child(name)) return
    const output = join(dir, out.text, name)
    if (outputs.has(output)) return
    outputs.set(output, join(dir, file.text))
  }
  return { path, outputs }
}
