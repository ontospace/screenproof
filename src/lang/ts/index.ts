// The TypeScript and JavaScript front end. Syntax is synchronous plain data; every type query is a promise.
export * from "tsrs/ast"
export * from "./compat"
export type { IndexInfo, Signature, Symbol, Type } from "./checker"
export { TypeChecker } from "./checker"
export { closeCompiler, createProgram, parseSources, syntaxErrorsOf } from "./client"
export type { CompilerOptions, CompilerProgram, Diagnostic, ImportEdge, SourceInput } from "./client"
