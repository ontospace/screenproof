// Library semantics are available to generated concrete calls only.
// The dependency is an explicit premise of that call. Ordinary symbolic
// analysis and user-supplied replay never see a replacement import.
import { localeResult, sheetResult } from "./float-sheet-values"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { Declaration } from "../../lang/ts"
import type { AutoProofOptions } from "./types"
import { value, type FloatModel, type FlowState, type Value } from "./float-model"
import type { JsPropertyKey } from "./float-symbols"

export type TrialLibrary = "zod" | "xlsx"
type Binding = "zod" | "schema" | "xlsx" | "utils" | "Intl"
type SchemaKind = "number" | "string" | "array" | "other"
export type LibraryValue = { readonly library?: Binding; readonly libraryMethod?: string; readonly schemaKind?: SchemaKind }
const enabled = new WeakMap<AutoProofOptions, TrialLibrary>()
export const withTrialLibrary = (opts: AutoProofOptions, lib: TrialLibrary) => {
  const next = { ...opts }
  enabled.set(next, lib)
  return next
}
export const sheetTrial = (m: FloatModel) => m.replayingInput && enabled.get(m.opts) === "xlsx"
const label = "This result assumes that "
export const importPremises = (m: FloatModel, s: Pick<FlowState, "notes">) => {
  if (!enabled.has(m.opts)) return
  const items = s.notes.filter((n) => n.startsWith(label))
  if (items.length) return items
}

export const libraryImport = (m: FloatModel, s: FlowState, spec: string, decl: Declaration): Value | undefined => {
  if (!m.replayingInput || enabled.get(m.opts) !== spec) return
  const { ts: t } = m
  const sf = decl.getSourceFile()
  const { line, character } = sf.getLineAndCharacterOfPosition(decl.getStart(sf))
  const location = sf.fileName + ":" + (line + 1) + ":" + (character + 1)
  if (spec === "xlsx" && t.isNamespaceImport(decl) && !isTypeOnlyImport(decl.parent)) {
    const assumption = label + "xlsx at " + location + " provides SheetJS 0.20 dense A1 worksheets, standard range decoding and cached text conversion without mutation."
    if (!s.notes.includes(assumption)) s.notes.push(assumption)
    return value({ kind: "known-object", library: "xlsx" })
  }
  if (spec === "zod" && t.isImportSpecifier(decl) && !decl.isTypeOnly && !isTypeOnlyImport(decl.parent.parent) && (decl.propertyName ?? decl.name).text === "z") {
    const assumption =
      label +
      "zod at " +
      location +
      " provides the Zod 4 schema constructors and modifiers used during initialization. They succeed without callbacks, argument mutation or other observable effects."
    if (!s.notes.includes(assumption)) s.notes.push(assumption)
    return value({ kind: "known-object", library: "zod" })
  }
}
const factories = new Set(["string", "number", "boolean", "enum", "object", "array", "unknown", "union"])
const modifiers = new Set(["nullable", "optional", "nullish", "default", "describe", "transform"])
// Wrapping a number or string changes its available methods. In particular,
// nullable() and transform() do not retain the numeric checks.
const supports = (v: LibraryValue, key: string) => {
  if (v.library === "xlsx") return false
  if (v.library === "Intl") return key === "getCanonicalLocales"
  if (v.library === "utils") return key === "format_cell" || key === "decode_range" || key === "sheet_to_json"
  if (v.library === "zod") return factories.has(key)
  if (key === "int") return v.schemaKind === "number"
  if (key === "max") return v.schemaKind === "number" || v.schemaKind === "array" || v.schemaKind === "string"
  return modifiers.has(key)
}
export const libraryProperty = (s: FlowState, v: LibraryValue, key: JsPropertyKey): Value | undefined => {
  const name = v.library
  if (!name) return
  if (name === "xlsx" && key === "utils") return value({ kind: "known-object", library: "utils" })
  if (!v.libraryMethod && typeof key === "string" && supports(v, key))
    return value({ kind: "known-object", callable: true, library: name, libraryMethod: key, schemaKind: v.schemaKind })
  s.gaps.add("unmodelled library property " + name + "." + String(key))
}
const validCall = (s: FlowState, method: string, args: readonly Value[]) => {
  const first = args[0]
  switch (method) {
    case "array":
      return args.length === 1 && first?.kind === "known-object" && first.library === "schema" && !first.libraryMethod
    case "object":
      return args.length === 1 && first?.kind === "ref" && s.heap.get(first.id)?.kind === "record"
    case "enum":
    case "union":
      return args.length === 1 && first?.kind === "ref" && s.heap.get(first.id)?.kind === "array"
    case "transform":
      return args.length === 1 && first?.kind === "fn"
    case "max":
      return args.length === 1 && first?.kind === "number"
    case "default":
      return args.length === 1
    case "describe":
      return args.length === 1 && first?.kind === "string"
    default:
      return args.length === 0
  }
}
export const libraryResult = (m: FloatModel, s: FlowState, target: LibraryValue, args: readonly Value[]): Value => {
  if (target.library === "utils" || target.library === "Intl" || target.library === "xlsx") {
    const result = target.libraryMethod && (target.library === "Intl" ? localeResult(m, s, args) : sheetResult(m, s, target.libraryMethod, args))
    if (result) return result
    s.gaps.add("unsupported arguments to " + target.library + "." + target.libraryMethod)
    return m.unknown("unavailable library result")
  }
  // A constructor produces a fresh schema, not an instance of its data
  // type. No parse, transform, catch or user refinement is assumed here.
  if (m.replayStarted || !target.libraryMethod || !validCall(s, target.libraryMethod, args)) {
    s.gaps.add("unsupported schema call requires the runtime library")
    return m.unknown("schema result")
  }
  const method = target.libraryMethod
  const schemaKind =
    method === "number" || method === "string" || method === "array" ? method : method === "max" || method === "int" || method === "describe" ? target.schemaKind : "other"
  return value({ kind: "known-object", library: "schema", schemaKind })
}
