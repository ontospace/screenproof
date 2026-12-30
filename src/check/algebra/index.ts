// lemmascript-exempt(io-adapter): Barrel export for P5 algebraic law checker and safe currency guard.
export {
  checkAlgebraLaws,
  checkCollectionLaw,
  checkCrdtMergeLaw,
  checkCurrencyOperation,
  checkCurrencyValue,
  checkOptimisticLaw,
  checkUndoRedoLaw,
  checkValidationSchemaLaw,
} from "./verify"
export type {
  AlgebraLawKind,
  AlgebraLawReport,
  AlgebraLawSuite,
  AlgebraViolation,
  CollectionViewSpec,
  CrdtSpec,
  CurrencyCheckResult,
  CurrencyCheckSpec,
  OptimisticSpec,
  UndoRedoSpec,
  ValidationSchemaSpec,
} from "./types"
