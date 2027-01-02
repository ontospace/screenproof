// Intermediate representation and public result types for the native TS-to-Dafny compiler.
import type { EngineReceipt } from "../../receipt"
import type { SharedAstCache, TsModule } from "./../ast-utils"
import type { BayleafBackend, BayleafMemberOutcome } from "./../bayleaf"
import type { VcCache } from "./../cache"

export type ContractKind =
  | "requires"
  | "ensures"
  | "may-throw"
  | "throws-iff"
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
  readonly level?: "smt-proved" | "property-checked"
}

export interface TrustBoundaryNote {
  readonly name: string
  readonly dafnyName?: string
  readonly check?: "number-truthiness" | "array-presence" | "call-completion"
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
    | "mixed-numeric"
    | "utf16-surrogate-pair"
    | "utf16-index"
}

export type IrType =
  | { readonly kind: "prim"; readonly name: "int" | "real" | "bool" | "string" | "nat" | "unit"; readonly runtime?: "bigint"; readonly mathematical?: true }
  | {
      readonly kind: "option"
      readonly holeOnly?: true
      readonly inputDefined?: true
      readonly inner: IrType
      readonly absence?: "undefined" | "null" | "both"
      readonly absentOnly?: true
    }
  | { readonly kind: "result"; readonly ok: IrType; readonly err: IrType }
  | { readonly kind: "seq"; readonly elem: IrType }
  | { readonly kind: "set"; readonly elem: IrType }
  | { readonly kind: "map"; readonly key: IrType; readonly value: IrType; readonly objectProperties?: true }
  | { readonly kind: "tuple"; readonly elems: readonly IrType[] }
  | { readonly kind: "named"; readonly name: string; readonly typeArgs?: readonly IrType[] }
  | { readonly kind: "literal"; readonly value: string | number | boolean }
  | { readonly kind: "unknown"; readonly observation?: "text-boolean" }

export interface IrField {
  readonly name: string
  readonly type: IrType
  readonly optional?: boolean
  /** Type before the optional modifier added the missing-key undefined. */
  readonly requiredType?: IrType
  readonly ownKey?: string
}

export interface IrVariant {
  readonly name: string
  readonly tag?: string | number | boolean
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

export type IrArrayEdit = {
  readonly operation: "push" | "unshift" | "pop" | "shift" | "reverse"
  readonly spread: readonly number[]
}

export type IrRecordProperty = { readonly name: string; readonly value: IrExpr; readonly ownKey?: string }

export type IrExpr =
  | { readonly kind: "int"; readonly value: number; readonly raw?: string; readonly allocationTag?: true }
  | { readonly kind: "real"; readonly value: number; readonly raw?: string; readonly binary64?: true }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "null"; readonly isUndefined?: boolean }
  | { readonly kind: "result" }
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "old"; readonly expr: IrExpr }
  | { readonly kind: "field"; readonly target: IrExpr; readonly field: string; readonly ownKey?: string; readonly unwrapOption?: true; readonly access?: "required" | "optional" }
  | { readonly kind: "index"; readonly target: IrExpr; readonly index: IrExpr; readonly arraySlot?: IrType; readonly access?: "required" | "optional" }
  | { readonly kind: "indexUpdate"; readonly target: IrExpr; readonly index: IrExpr; readonly value: IrExpr }
  | { readonly kind: "tupleItem"; readonly target: IrExpr; readonly position: number; readonly type: IrType }
  | { readonly kind: "seqInit"; readonly mapSlots?: true; readonly len: IrExpr; readonly name: string; readonly guard: IrExpr; readonly body: IrExpr; readonly elemType: IrType }
  | { readonly kind: "mapInit"; readonly target: IrExpr; readonly name: string; readonly keyType: IrType; readonly body: IrExpr; readonly valueType: IrType }
  | { readonly kind: "len"; readonly target: IrExpr }
  | {
      readonly kind: "binop"
      readonly op: IrBinOp
      readonly left: IrExpr
      readonly right: IrExpr
      readonly strict?: boolean
      readonly snapshotEquality?: true
      /** Compiler-generated reference IDs use mathematical integer arithmetic. */
      readonly referenceId?: true
      readonly division?: "number" | "bigint"
    }
  | { readonly kind: "unop"; readonly op: "!" | "-"; readonly expr: IrExpr }
  | { readonly kind: "ternary"; readonly cond: IrExpr; readonly thenExpr: IrExpr; readonly elseExpr: IrExpr }
  | {
      readonly kind: "let"
      readonly name: string
      readonly value: IrExpr
      readonly body: IrExpr
      readonly bindingType?: IrType
      readonly checks?: readonly IrExpr[]
      readonly structuralView?: { readonly source: IrType; readonly target: IrType; readonly fields: readonly string[] }
    }
  | {
      readonly kind: "call"
      readonly name: string
      readonly args: readonly IrExpr[]
      readonly parameterTypes?: readonly IrType[]
      readonly typeParameters?: readonly string[]
      readonly typeArguments?: readonly IrType[]
      readonly returnType?: IrType
      readonly arrayEdit?: IrArrayEdit
      /** An instance method whose contract receiver still has source names. */
      readonly pendingMethod?: true
      /** Source method lookup must complete before evaluating any arguments. */
      readonly sourceMethod?: string
      /** Spread and toReversed visit every index, unlike slice and concat. */
      readonly materializeHoles?: true
      readonly ownSlotTest?: true
      readonly integerToBinary64?: true
      /** ECMAScript Number spelling, distinct from exact BigInt conversion. */
      readonly numberToString?: true
      readonly numberTruthiness?: true
    }
  | { readonly kind: "seq"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "set"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "map"; readonly entries: readonly { readonly key: IrExpr; readonly value: IrExpr }[] }
  | { readonly kind: "tuple"; readonly elems: readonly IrExpr[] }
  | { readonly kind: "record"; readonly typeName: string; readonly fields: readonly IrRecordProperty[] }
  | { readonly kind: "recordUpdate"; readonly base: IrExpr; readonly updates: readonly IrRecordProperty[] }
  | { readonly kind: "datatypeCtor"; readonly ctorName: string; readonly args: readonly IrRecordProperty[] }
  | { readonly kind: "isVariant"; readonly target: IrExpr; readonly ctorName: string }
  | {
      readonly kind: "quant"
      readonly elementRefinement?: true
      readonly quantifier: "forall" | "exists"
      readonly vars: readonly { readonly name: string; readonly type?: IrType }[]
      readonly body: IrExpr
    }
  | { readonly kind: "raw"; readonly code: string }

export type IrStmt =
  | { readonly kind: "throw" }
  | {
      readonly kind: "varDecl"
      readonly name: string
      readonly type?: IrType
      readonly init?: IrExpr
      readonly mutable: boolean
      readonly ready?: string
      readonly frozenReference?: true
      /** A method also returns the state of each reference supplied at entry. */
      readonly effects?: readonly IrParam[]
      /** Connect a returned Map to the receiver using the checked post-state. */
      readonly mapResult?: { readonly field: string; readonly receiver: string; readonly postMetadata: string }
    }
  | {
      readonly kind: "assign"
      readonly target: string
      readonly value: IrExpr
      readonly index?: IrExpr
      readonly mutatesReference?: "array-write" | "array-edit" | "record-field" | "map-write" | "map-edit" | "map-effect" | "set-edit"
      readonly referenceTarget?: IrExpr
      /** Original collection mutation for edits lowered as a local value assignment. */
      readonly collectionEdit?: "set-edit" | "map-edit"
    }
  | { readonly kind: "if"; readonly cond: IrExpr; readonly thenBranch: readonly IrStmt[]; readonly elseBranch?: readonly IrStmt[] }
  | {
      readonly kind: "while"
      readonly cond: IrExpr
      /** A return from this expanded body sets the flag and exits the loop. */
      readonly frameReady?: string
      readonly invariants: readonly IrExpr[]
      /** Source invariants follow any compiler-generated bounds in the same order. */
      readonly invariantClauses?: readonly ContractDirective[]
      readonly explicitDecreases?: boolean
      readonly decreases: readonly IrExpr[]
      readonly body: readonly IrStmt[]
      readonly step?: readonly IrStmt[]
    }
  | { readonly kind: "return"; readonly value?: IrExpr; readonly identity?: IrExpr }
  | { readonly kind: "break" }
  | { readonly kind: "continue" }
  | { readonly kind: "assert"; readonly expr: IrExpr; readonly errorMessage?: string; readonly frameDepth?: number }
  | { readonly kind: "block"; readonly stmts: readonly IrStmt[]; readonly frame?: IrCallFrame }
  | { readonly kind: "expr"; readonly expr: IrExpr }
  | { readonly kind: "ghost"; readonly name: string; readonly declare: boolean; readonly expr: IrExpr }
  | { readonly kind: "havoc"; readonly target: string; readonly type?: IrType; readonly referenceMetadata?: true }

export interface IrParam {
  readonly name: string
  readonly type: IrType
  readonly sourceParameter?: string
}

export interface IrCallFrame {
  readonly callee: string
  readonly args: readonly string[]
  /** Positions where an exact integer local binds a number-order parameter. */
  readonly rankArguments?: readonly number[]
  readonly slot: string
  readonly ready: string
  /** Propose checked postconditions for the recursive owner's scalar Map. */
  readonly mapAlias?: {
    readonly field: string
    readonly position: number
    readonly owner: string
    readonly ownerId: string
    readonly input: string
    readonly inputId: string
    readonly resultId: string
  }
}

export interface IrConst {
  readonly name: string
  readonly type: IrType
  readonly value: IrExpr
  readonly line: number
}

export interface IrFunction {
  readonly arrayElementReads?: readonly IrType[]
  readonly name: string
  readonly dafnyName: string
  readonly params: readonly IrParam[]
  readonly returnType: IrType
  readonly typeParams: readonly string[]
  /** Type parameters constrained strictly to `string` or `boolean` (no object identity or NaN/-0). */
  readonly primitiveTypeParams?: ReadonlySet<string>
  readonly bigintArithmetic?: boolean
  /** Generated integer result, including recursive index searches. */
  readonly integerResult?: true
  readonly isMethod: boolean
  readonly isLemma?: boolean
  /** The emitted function body is an exact scalar specification. Dafny must
   * independently verify the imperative implementation against that body. */
  readonly byMethod?: true
  readonly isPure: boolean
  readonly isExtern: boolean
  readonly isRecursive: boolean
  /** One mutable scalar Map reachable from a state record and an explicit numeric measure. */
  readonly recursiveMap?: { readonly owner: string; readonly map: string; readonly cursor: string }
  readonly requires: readonly IrExpr[]
  readonly requiresText?: readonly string[]
  readonly ensures: readonly IrExpr[]
  readonly ensuresText?: readonly string[]
  /** A terminal throw or explicit permission for an exceptional completion.
   * The source interpreter and verifier check the same input predicate. */
  readonly abruptOnly?: true
  readonly exceptional?: { readonly allowed: IrExpr; readonly text: string; readonly normal: IrExpr; readonly exact?: true }
  /** Position of each source clause after inserting compiler-generated obligations. */
  readonly sourcePostconditions?: readonly number[]
  readonly decreases: readonly IrExpr[]
  readonly body: readonly IrStmt[]
  readonly bodyExpr?: IrExpr
  readonly line: number
  readonly filePath: string
  readonly hasContracts: boolean
  readonly explicitReal?: boolean
  readonly hasReferenceModel?: boolean
  /** An input or result of a JavaScript function that needs a JSDoc type. */
  readonly missingType?: string
  /** Original calls replaced by their source frames. Contracts on these callees remain separate proof obligations. */
  readonly expandedCalls?: readonly string[]
  /** Expanded loops need no identity hypotheses on a preceding call's outputs. */
  readonly valueLoopFrames?: true
  /** The source parameter list needs JavaScript binding semantics beyond positional assignment. */
  readonly unresolvedCallParameters?: boolean
  /** A pure primitive default can be quantified by the root proof only. */
  readonly inertDefaultBindings?: true
  /** Integer-position operands that must use the ordered Number representation. */
  readonly uncertifiedUtf16Inputs?: ReadonlySet<IrExpr>
  readonly resultIdentity?: string
  readonly resultIdentityType?: IrType
  readonly postStateOutputs?: readonly IrParam[]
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
  /** Typed source bodies before identity ghosts and mutation snapshots. */
  readonly sourceFunctions?: ReadonlyMap<string, IrFunction>
  /** Parameter domains before Number fields are translated to solver carriers. */
  readonly sourceTypes?: readonly IrTypeDecl[]
  /** Source expressions still refer to constants inlined by the numeric compiler. */
  readonly sourceConsts?: readonly IrConst[]
  readonly orderedNumbers?: boolean
  /** Earlier checked callees, available as candidates for local frame contracts. */
  readonly proofFrames?: ReadonlyMap<string, IrFunction>
  readonly trustNotes: readonly TrustBoundaryNote[]
  readonly findings: readonly ContractFinding[]
  readonly options: Readonly<Record<string, string>>
  readonly backend?: string
  readonly hasMixedIo: boolean
  readonly preludeHelpers: readonly string[]
}

export interface EmitDafnyResult {
  readonly dfySource: string
  readonly frameDependency?: { readonly checks: readonly string[]; readonly source: string }
  readonly frameMembers?: ReadonlySet<string>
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
  /** Split the proof's verification conditions so the solver checks each assertion independently. */
  readonly isolateAssertions?: boolean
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
  readonly confirmedObligation?: boolean
  readonly replayed?: true
  readonly filePath?: string
  readonly message: string
}

export interface TsDafnyVerifyResult {
  readonly filePath: string
  readonly status: "verified" | "sat" | "unknown" | "timeout" | "unavailable" | "error" | "skipped"
  readonly backendUsed?: "native" | "wasm"
  readonly verifiedCount: number
  readonly verifiedFunctions?: readonly string[]
  readonly exceptionalCompletions?: readonly {
    readonly functionName: string
    readonly line: number
    readonly mayThrow: string
    readonly throwsIff?: string
    readonly ensures: string
  }[]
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
