import { observe } from "./float-demand"
import { CellStore } from "./float-cells"
import { FlowHeap } from "./float-heap-store"
import type { TsExpression } from "../ast-utils"
import { textValue, selectValue, nullish, type Value, type FlowState, type FloatModel, type ConditionState } from "./float-model"
import { constOf, type Scalar } from "./float-terms"
import { excludesType } from "./float-untyped"
export const concreteValue = (v: Value): Scalar | string | null | undefined => {
  if (constOf(v.nil) === true) return null
  if (constOf(v.undef) === true || constOf(nullish(v)) !== false) return undefined
  if (v.kind === "number" || v.kind === "bool") return constOf(v.scalar)
  return v.kind === "string" ? v.text : undefined
}

export const symbolCell = async (m: FloatModel, node: TsExpression | import("../../lang/ts").Identifier): Promise<string | undefined> => {
  const { ts, prog } = m
  if (ts.isIdentifier(node) && ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node) {
    // The syntax denotes both a new property and a read of the lexical
    // variable. Use the same cell for capture analysis and evaluation.
    const source = await prog.checker.getShorthandAssignmentValueSymbol(node.parent)
    const d = (source && source.flags & ts.SymbolFlags.Alias ? await prog.checker.getAliasedSymbol(source) : source)?.valueDeclaration
    if (d && (ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isParameter(d) || ts.isFunctionDeclaration(d) || ts.isClassDeclaration(d) || ts.isEnumDeclaration(d))) {
      if (d.name && ts.isIdentifier(d.name)) return await prog.symbolId(d.name)
    }
  }
  return await prog.symbolId(node)
}

// Do not allocate empty activation stores per lookup or obligation.
// Preserve path-local diagnostics, unresolved imports and the live
// induction objects, whose accepted facts may be completed later.
export const snapshotCondition = (s: ConditionState): ConditionState => ({
  concrete: s.concrete,
  effects: s.effects,
  unresolvedImports: s.unresolvedImports,
  startupProjection: s.startupProjection,
  facts: [...s.facts],
  domains: s.domains.fork(),
  notes: [...s.notes],
  gaps: new Set(s.gaps),
  loopFacts: [...s.loopFacts],
})

// Projected induction relations still supply FlowState objects as keys to
// the tracked-value getters. Those states own independent empty stores.
export const snapshotObligation = (s: FlowState): FlowState => ({
  ...s,
  ...snapshotCondition(s),
  cells: new CellStore(),
  heap: new FlowHeap(),
  edits: [],
  escapedFns: new Set(),
  escapedRefs: new Set(),
})

// A typeof expression is total even on undefined. Keep its cases in the
// data domain instead of multiplying the entire CFG by three at each read.
const tags = new WeakMap<Value, Value>()
export const runtimeType = (m: FloatModel, v: Value): Value => {
  observe(v)
  const prior = tags.get(v)
  if (prior) return prior
  const ty =
    v.kind === "bool"
      ? "boolean"
      : v.kind === "fn" || v.kind === "settler" || (v.kind === "known-object" && v.callable)
        ? "function"
        : v.kind === "number" || v.kind === "string" || v.kind === "symbol"
          ? v.kind
          : "object"
  let tag = textValue(ty)
  if (v.kind === "opaque" || m.runtimeInputs.has(v)) {
    for (const k of ["function", "boolean", "symbol", "bigint", "number", "string"]) {
      if (excludesType(v, k)) continue
      tag = selectValue(m.fresh("runtime type " + k, "Bool", false), textValue(k), tag)!
    }
  }
  const result = selectValue(v.undef, textValue("undefined"), selectValue(v.nil, textValue("object"), tag)!)!
  if (v.kind === "opaque" || m.runtimeInputs.has(v)) tags.set(v, result)
  return result
}
