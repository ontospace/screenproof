// The TypeScript and JavaScript front end. Syntax is synchronous plain data; every type query is a promise.
export * from "tsrs/ast"
export * from "./compat"
// These replace the tsrs exports of the same name.
export { isBindingElement, isExternalModule, isOmittedExpression } from "./compat"
export type { BindingElement } from "./compat"
export type { IndexInfo, Signature, Symbol, Type } from "./checker"
export { TypeChecker } from "./checker"
export {
  CompilerAbortedError,
  CompilerLostError,
  closeCompiler,
  compilerApi,
  compilerVersion,
  createProgram,
  parseSource,
  parseSources,
  syntaxErrorsOf,
  transpileModule,
} from "./client"
export type { CompilerOptions, CompilerProgram, Diagnostic, ImportEdge, ParseSourcesOptions, SourceInput } from "./client"
export { createModuleHost, parseJsonc } from "./resolve"
export type { ModuleHost, ResolvedModule } from "./resolve"
export { version } from "tsrs"
