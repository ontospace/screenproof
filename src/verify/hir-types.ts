// lemmascript-exempt(io-adapter): SSA-HIR algebraic type definitions for TypeScript lowering.

export type HirType =
  | { readonly kind: "int" }
  | { readonly kind: "real" }
  | { readonly kind: "bool" }
  | { readonly kind: "string" }
  | { readonly kind: "void" }
  | { readonly kind: "unknown"; readonly name?: string }
  | { readonly kind: "ref"; readonly name: string }
  | { readonly kind: "array"; readonly element: HirType }
  | { readonly kind: "record"; readonly fields: readonly { readonly name: string; readonly type: HirType; readonly optional?: boolean }[] }
  | {
      readonly kind: "union"
      readonly tagField: string
      readonly variants: readonly { readonly tag: string; readonly fields: readonly { readonly name: string; readonly type: HirType }[] }[]
    }

export type HirBinOp = "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
export type HirUnOp = "!" | "-"

export type HirExpr =
  | { readonly kind: "int"; readonly value: number }
  | { readonly kind: "real"; readonly value: number }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "field"; readonly target: HirExpr; readonly field: string }
  | { readonly kind: "index"; readonly target: HirExpr; readonly index: HirExpr }
  | { readonly kind: "len"; readonly target: HirExpr }
  | { readonly kind: "binop"; readonly op: HirBinOp; readonly left: HirExpr; readonly right: HirExpr }
  | { readonly kind: "unop"; readonly op: HirUnOp; readonly expr: HirExpr }
  | { readonly kind: "if"; readonly cond: HirExpr; readonly thenExpr: HirExpr; readonly elseExpr: HirExpr }
  | { readonly kind: "record"; readonly typeName?: string; readonly fields: readonly { readonly name: string; readonly value: HirExpr }[] }
  | { readonly kind: "update"; readonly base: HirExpr; readonly updates: readonly { readonly name: string; readonly value: HirExpr }[] }
  | { readonly kind: "array"; readonly items: readonly HirExpr[] }
  | { readonly kind: "call"; readonly name: string; readonly args: readonly HirExpr[] }
  | { readonly kind: "quant"; readonly quantifier: "forall" | "exists"; readonly param: string; readonly source: HirExpr; readonly body: HirExpr }
  | { readonly kind: "let"; readonly name: string; readonly value: HirExpr; readonly body: HirExpr }

export interface HirParam {
  readonly name: string
  readonly type: HirType
}
export interface HirTypeDecl {
  readonly name: string
  readonly type: HirType
}
export interface HirFunction {
  readonly name: string
  readonly exported: boolean
  readonly params: readonly HirParam[]
  readonly returnType: HirType
  readonly body: HirExpr
  readonly isLaw: boolean
}
export interface HirComponentSkeleton {
  readonly name: string
  readonly props: readonly string[]
  readonly hooks: readonly string[]
  readonly jsxTags: readonly string[]
  readonly eventHandlers: readonly string[]
}
export interface HirMachineInfo {
  readonly stateTypeName: string
  readonly messageTypeName?: string
  readonly messageType?: HirType
  readonly initName: string
  readonly updateName: string
  readonly invariantName: string
  readonly updateWrapsState: boolean
}
export interface HirModule {
  readonly file: string
  readonly types: readonly HirTypeDecl[]
  readonly functions: readonly HirFunction[]
  readonly machine?: HirMachineInfo
  readonly components: readonly HirComponentSkeleton[]
  readonly unsupported: readonly string[]
}
