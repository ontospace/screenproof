import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import { createDataflowProgram, type DataflowProgram } from "./ts-dataflow"

export type ReactiveFramework = "vue" | "solid" | "svelte" | "angular" | "preact" | "effect"
type Declaration = import("typescript").Declaration
type Fn = import("typescript").FunctionLikeDeclaration

const MODULES: Record<ReactiveFramework, readonly string[]> = {
  vue: ["vue", "@vue/reactivity", "@vue/runtime-core", "pinia", "fp-ts/Either"],
  solid: ["solid-js", "solid-js/store"],
  svelte: ["svelte"],
  angular: ["@angular/core", "@angular/core/rxjs-interop", "rxjs", "rxjs/operators"],
  preact: ["@preact/signals", "@preact/signals-core", "@preact/signals-react"],
  effect: ["effect"],
}

export interface ReactiveBindings {
  readonly ts: TsModule
  readonly program: DataflowProgram
  readonly sf: TsSourceFile
  readonly framework: ReactiveFramework
  readonly auto: ReadonlySet<string>
  key(node: TsNode): string | undefined
  declaration(node: TsNode): Declaration | undefined
  api(expr: TsExpression): string | undefined
  builtin(expr: TsExpression, name: string): boolean
  callback(expr: TsExpression | undefined): Fn | undefined
  constant(expr: TsExpression): TsExpression | undefined
}

export const walkReactiveAst = (ts: TsModule, root: TsNode, use: (node: TsNode) => void): void => {
  use(root)
  ts.forEachChild(root, (child) => walkReactiveAst(ts, child, use))
}

export const createReactiveBindings = (
  ts: TsModule,
  source: TsSourceFile,
  framework: ReactiveFramework,
  auto: ReadonlySet<string> = new Set(),
  reusable?: DataflowProgram
): ReactiveBindings => {
  const current = reusable?.ts === ts ? reusable.getSourceFile(source.fileName) : undefined
  const program = reusable !== undefined && current?.text === source.text ? reusable : createDataflowProgram(ts, [{ path: source.fileName, code: source.text }])
  const sf = program.getSourceFile(source.fileName) ?? source
  const raw = (n: TsNode) => program.checker.getSymbolAtLocation(n)
  const declaration = (n: TsNode): Declaration | undefined => {
    const sym = raw(n)
    return sym?.valueDeclaration ?? sym?.declarations?.[0]
  }
  const constant = (expression: TsExpression): TsExpression | undefined => {
    const expr = unwrapExpr(ts, expression)
    if (!ts.isIdentifier(expr)) return undefined
    const decl = declaration(expr)
    if (!decl || !ts.isVariableDeclaration(decl) || !ts.isVariableDeclarationList(decl.parent)) return undefined
    return (decl.parent.flags & ts.NodeFlags.Const) !== 0 ? decl.initializer : undefined
  }
  const moduleOf = (decl: TsNode | undefined): string | undefined => {
    for (let n = decl; n; n = n.parent) {
      if (ts.isImportDeclaration(n)) return ts.isStringLiteral(n.moduleSpecifier) ? n.moduleSpecifier.text : undefined
      if (ts.isSourceFile(n)) break
    }
    return undefined
  }
  const apiOf = (expr: TsExpression, seen: Set<TsNode>): string | undefined => {
    const e = unwrapExpr(ts, expr)
    if (seen.has(e)) return undefined
    seen.add(e)
    if (ts.isIdentifier(e)) {
      const decl = declaration(e)
      if (decl && ts.isImportSpecifier(decl) && !decl.isTypeOnly && !decl.parent.parent.isTypeOnly && MODULES[framework].includes(moduleOf(decl) ?? "")) {
        const name = decl.propertyName?.text ?? decl.name.text
        return moduleOf(decl) === "fp-ts/Either" ? `Either.${name}` : name
      }
      if (!decl && auto.has(e.text)) return e.text
      const init = constant(e)
      return init !== undefined ? apiOf(init, seen) : undefined
    }
    if (ts.isPropertyAccessExpression(e)) {
      if (framework === "angular" && e.name.text === "required" && apiOf(e.expression, seen) === "model") return "model.required"
      const decl = declaration(e.expression)
      if (decl && ts.isNamespaceImport(decl) && !decl.parent.isTypeOnly && MODULES[framework].includes(moduleOf(decl) ?? ""))
        return moduleOf(decl) === "fp-ts/Either" ? `Either.${e.name.text}` : e.name.text
      if (ts.isIdentifier(e.expression) && !decl && auto.has(e.expression.text) && auto.has(`${e.expression.text}.${e.name.text}`)) return `${e.expression.text}.${e.name.text}`
    }
    return undefined
  }
  const callback = (expr: TsExpression | undefined): Fn | undefined => {
    const visited = new Set<TsNode>()
    for (let current = expr; current !== undefined;) {
      const e = unwrapExpr(ts, current)
      if (visited.has(e)) return undefined
      visited.add(e)
      if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return e
      const decl = declaration(e)
      if (decl && (ts.isFunctionDeclaration(decl) || ts.isMethodDeclaration(decl)) && decl.body) return decl
      current = constant(e)
    }
    return undefined
  }
  const builtin = (expression: TsExpression, name: string): boolean => {
    const e = unwrapExpr(ts, expression)
    const symbol = raw(e)
    return ts.isIdentifier(e) && e.text === name && (symbol === undefined || symbol.declarations?.every((d) => d.getSourceFile() !== sf) === true)
  }
  return { ts, program, sf, framework, auto, key: program.symbolId, declaration, api: (e) => apiOf(e, new Set()), builtin, callback, constant }
}
