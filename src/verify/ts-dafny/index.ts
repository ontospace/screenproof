// Public barrel for Screenproof's native TypeScript-to-Dafny compiler and Bayleaf verifier.
export { hasContractDirective, parseContractLines, parseContracts, type ParsedContracts } from "./contracts"
export { resolveCrossModuleUnit, type CrossModuleOptions, type ResolvedUnit } from "./cross-module"
export { emitTsModuleDafny } from "./emit"
export { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
export { lowerTsModule } from "./lower-stmt"
export { collectTypeDecls, createTypeEnv, formatIrType, lowerTypeNode, type TypeEnv } from "./lower-types"
export { checkContractMutations, generateContractMutants } from "./mutation"
export type {
  ContractDirective,
  ContractFinding,
  ContractFindingRuleId,
  ContractKind,
  ContractMutant,
  ContractSource,
  EmitDafnyResult,
  IrBinOp,
  IrConst,
  IrExpr,
  IrField,
  IrFunction,
  IrModule,
  IrParam,
  IrStmt,
  IrType,
  IrTypeDecl,
  IrVariant,
  MutationCheckResult,
  MutationDetail,
  TranslatedCounterexample,
  TrustBoundaryNote,
  TsDafnyVerifyOptions,
  TsDafnyVerifyResult,
} from "./types"
export { verifyTsFilesWithBayleaf, verifyTsModuleWithBayleaf } from "./verify"
