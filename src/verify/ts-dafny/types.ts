// Intermediate representation and public result types for the native TS-to-Dafny compiler.
import type { EngineReceipt } from "../../receipt"
import type { SharedAstCache, TsModule } from "./../ast-utils"
import type { BayleafBackend, BayleafMemberOutcome } from "./../bayleaf"
import type { VcCache } from "./../cache"

export type ContractKind =
  | "requires"
  | "ensures"
  | "invariant"
  | "decreases"
  | "assert"
  | "type"
  | "declare-type"
  | "ghost"
  | "extern"
  | "skip"
  | "verify"
  | "option"
  | "backend"
  | "assume"

export type ContractSource = "slash-at" | "jsdoc"

export interface ContractDirective {
  readonly kind: ContractKind
  readonly expr: string
  readonly line: number
  readonly column: number
  readonly pos: number
  readonly end: number
  readonly source: ContractSource
  readonly raw: string
  readonly varName?: string
  readonly typeName?: string
  readonly reason?: string
}

export type ContractFindingRuleId = "ts/contract-assume-forbidden" | "ts/contract-unread-annotation" | "ts/contract-error" | "ts/contract-violation" | "ts/trust-boundary"

export interface ContractFinding {
  readonly ruleId: ContractFindingRuleId
  readonly severity: "error" | "warning" | "info" | "inconclusive"
  readonly message: string
  readonly filePath: string
  readonly line: number
  readonly column: number
  readonly functionName?: string
  readonly counterexample?: string
}

export interface TrustBoundaryNote {
  readonly name: string
  readonly reason: string
  readonly line: number
  readonly filePath: string
  readonly kind:
    | "extern"
    | "unlowerable-call"
    | "mixed-io"
    | "unsupported-stmt"
    | "skip"
    | "float-semantics"
    | "aliasing-mutation"
    | "unlowerable-expr"
    | "loose-equality"
    | "utf16-surrogate-pair"
}

export type IrType =
  | { readonly kind: "prim"; readonly name: "int" | "real" | "bool" | "string" | "nat" | "unit" }
  | { readonly kind: "option"; readonly inner: IrType }
  | { readonly kind: "result"; readonly ok: IrType; readonly err: IrType }
  | { readonly kind: "seq"; readonly elem: IrType }
  | { readonly kind: "set"; readonly elem: IrType }
  | { readonly kind: "map"; readonly key: IrType; readonly value: IrType }
  | { readonly kind: "tuple"; readonly elems: readonly IrType[] }
  | { readonly kind: "named"; readonly name: string; readonly typeArgs?: readonly IrType[] }
  | { readonly kind: "literal"; readonly value: string | number | boolean }
  | { readonly kind: "unknown" }

export interface IrField {
  readonly name: string
  readonly type: IrType
  readonly optional?: boolean
}

export interface IrVariant {
  readonly name: string
  readonly tag?: string
  readonly fields: readonly IrField[]
}

export type IrTypeDecl =
  | {
      readonly kind: "alias"
      readonly name: string
      readonly typeParams: readonly string[]
      readonly target: IrType
      readonly literalValues?: readonly (string | number | boolean)[]
    }
  | { readonly kind: "record"; readonly name: string; readonly typeParams: readonly string[]; readonly fields: readonly IrField[] }
  | { readonly kind: "datatype"; readonly name: string; readonly typeParams: readonly string[]; readonly variants: readonly IrVariant[]; readonly tagField?: string }
  | { readonly kind: "opaque"; readonly name: string }

export type IrBinOp = "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "==>" | "<==>" | "in" | "!in"

export type IrExpr =
  | { readonly kind: "int"; readonly value: number; readonly raw?: string }
  | { readonly kind: "real"; readonly value: number; readonly raw?: string }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "null"; readonly isUndefined?: boolean }
  | { readonly kind: "result" }
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "old"; readonly expr: IrExpr }
  | { readonly kind: "field"; readonly target: IrExpr; readonly field: string }
  | { readonly kind: "index"; readonly target: IrExpr; readonly index: IrExpr }
  | { readonly kind: "len"; readonly target: IrExpr }
  | { readonly kind: "binop"; readonly op: IrBinOp; readonly left: IrExpr; readonly right: IrExpr }
  | { readonly kind: "unop"; readonly op: "!" | "-"; readonly expr: IrExpr }
  | { readonly kind: "ternary"; readonly cond: IrExpr; readonly thenExpr: IrExpr; readonly elseExpr: IrExpr }
  | { readonly kind: "let"; readonly name: string; readonly value: IrExpr; readonly body: IrExpr }
  | { readonly kind: "call"; readonly name: string; readonly args: readonly IrExpr[] }
  | { readonly kind: "seq"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "set"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "map"; readonly entries: readonly { readonly key: IrExpr; readonly value: IrExpr }[] }
  | { readonly kind: "tuple"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "record"; readonly typeName: string; readonly fields: readonly { readonly name: string; readonly value: IrExpr }[] }
  | { readonly kind: "recordUpdate"; readonly base: IrExpr; readonly updates: readonly { readonly name: string; readonly value: IrExpr }[] }
  | { readonly kind: "datatypeCtor"; readonly ctorName: string; readonly args: readonly { readonly name: string; readonly value: IrExpr }[] }
  | { readonly kind: "isVariant"; readonly target: IrExpr; readonly ctorName: string }
  | { readonly kind: "quant"; readonly quantifier: "forall" | "exists"; readonly vars: readonly { readonly name: string; readonly type?: IrType }[]; readonly body: IrExpr }
  | { readonly kind: "raw"; readonly code: string }

export type IrStmt =
  | { readonly kind: "varDecl"; readonly name: string; readonly type?: IrType; readonly init?: IrExpr; readonly mutable: boolean }
  | { readonly kind: "assign"; readonly target: string; readonly value: IrExpr; readonly index?: IrExpr }
  | { readonly kind: "if"; readonly cond: IrExpr; readonly thenBranch: readonly IrStmt[]; readonly elseBranch?: readonly IrStmt[] }
  | {
      readonly kind: "while"
      readonly cond: IrExpr
      readonly invariants: readonly IrExpr[]
      readonly decreases: readonly IrExpr[]
      readonly body: readonly IrStmt[]
      readonly step?: readonly IrStmt[]
    }
  | { readonly kind: "return"; readonly value?: IrExpr }
  | { readonly kind: "break" }
  | { readonly kind: "continue" }
  | { readonly kind: "assert"; readonly expr: IrExpr }
  | { readonly kind: "block"; readonly stmts: readonly IrStmt[] }
  | { readonly kind: "expr"; readonly expr: IrExpr }
  | { readonly kind: "ghost"; readonly code: string }
  | { readonly kind: "havoc"; readonly target: string; readonly type?: IrType }

export interface IrParam {
  readonly name: string
  readonly type: IrType
}

export interface IrConst {
  readonly name: string
  readonly type: IrType
  readonly value: IrExpr
  readonly line: number
}

export interface IrFunction {
  readonly name: string
  readonly dafnyName: string
  readonly params: readonly IrParam[]
  readonly returnType: IrType
  readonly typeParams: readonly string[]
  readonly isMethod: boolean
  readonly isPure: boolean
  readonly isExtern: boolean
  readonly isRecursive: boolean
  readonly requires: readonly IrExpr[]
  readonly ensures: readonly IrExpr[]
  readonly ensuresText?: readonly string[]
  readonly decreases: readonly IrExpr[]
  readonly body: readonly IrStmt[]
  readonly bodyExpr?: IrExpr
  readonly line: number
  readonly filePath: string
  readonly hasContracts: boolean
  readonly explicitReal?: boolean
  readonly trustNotes: readonly TrustBoundaryNote[]
  readonly usesPrelude: boolean
}

export interface IrModule {
  readonly name: string
  readonly filePath: string
  readonly types: readonly IrTypeDecl[]
  readonly consts: readonly IrConst[]
  readonly functions: readonly IrFunction[]
  readonly helperFunctions?: readonly IrFunction[]
  readonly trustNotes: readonly TrustBoundaryNote[]
  readonly findings: readonly ContractFinding[]
  readonly options: Readonly<Record<string, string>>
  readonly backend?: string
  readonly hasMixedIo: boolean
  readonly preludeHelpers: readonly string[]
}

export interface EmitDafnyResult {
  readonly dfySource: string
  readonly memberMap: ReadonlyMap<
    string,
    {
      readonly name: string
      readonly line: number
      readonly filePath: string
      readonly params?: readonly string[]
      readonly isMethod?: boolean
      readonly hasReturn?: boolean
      readonly ensuresText?: readonly string[]
    }
  >
  readonly usedPrelude: readonly string[]
}

export interface TsDafnyVerifyOptions {
  readonly filePath?: string
  readonly timeoutMs?: number
  readonly seeds?: readonly number[]
  readonly backend?: BayleafBackend
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
  readonly ts?: TsModule
  readonly signal?: AbortSignal
  readonly skipVacuityCheck?: boolean
  readonly files?: ReadonlyMap<string, string>
  readonly resolveImports?: boolean
  readonly readFile?: (absPath: string) => string | undefined
}

export interface TranslatedCounterexample {
  readonly functionName?: string
  readonly line?: number
  readonly bindings?: string
  readonly hasRawCounterexample?: boolean
  readonly message: string
}

export interface TsDafnyVerifyResult {
  readonly filePath: string
  readonly status: "verified" | "sat" | "unknown" | "timeout" | "unavailable" | "error" | "skipped"
  readonly backendUsed?: "native" | "wasm"
  readonly verifiedCount: number
  readonly failedCount: number
  readonly members: readonly BayleafMemberOutcome[]
  readonly findings: readonly ContractFinding[]
  readonly trustBoundary: readonly TrustBoundaryNote[]
  readonly counterexample?: string
  readonly counterexamples: readonly TranslatedCounterexample[]
  readonly dfySource: string
  readonly durationMs: number
  readonly cached?: boolean
  readonly reason?: string
  readonly receipt?: EngineReceipt
}

export interface ContractMutant {
  readonly id: string
  readonly functionName: string
  readonly line: number
  readonly originalOp: string
  readonly mutatedOp: string
  readonly mutatedCode: string
}

export interface MutationDetail {
  readonly mutant: ContractMutant
  readonly outcome: "killed" | "survived" | "inconclusive"
  readonly status: TsDafnyVerifyResult["status"]
  readonly reason?: string
}

export interface MutationCheckResult {
  readonly filePath: string
  readonly originalVerified: boolean
  readonly totalMutants: number
  readonly killed: number
  readonly survived: number
  readonly inconclusive: number
  readonly details: readonly MutationDetail[]
  readonly reason?: string
}
