import type { IrExpr } from "./types"

/** Traverse all child values, including fields nested in data constructors. */
export const childrenOf = (e: IrExpr): readonly IrExpr[] => {
  switch (e.kind) {
    case "binop":
      return [e.left, e.right]
    case "old":
    case "unop":
      return [e.expr]
    case "ternary":
      return [e.cond, e.thenExpr, e.elseExpr]
    case "call":
      return e.args
    case "quant":
      return [e.body]
    case "let":
      return [e.value, ...(e.checks ?? []), e.body]
    case "field":
    case "len":
    case "isVariant":
      return [e.target]
    case "index":
      return [e.target, e.index]
    case "indexUpdate":
      return [e.target, e.index, e.value]
    case "tupleItem":
      return [e.target]
    case "seqInit":
      return [e.len, e.guard, e.body]
    case "mapInit":
      return [e.target, e.body]
    case "seq":
    case "tuple":
    case "set":
      return e.elems
    case "record":
      return e.fields.map((f) => f.value)
    case "recordUpdate":
      return [e.base, ...e.updates.map((f) => f.value)]
    case "datatypeCtor":
      return e.args.map((f) => f.value)
    case "map":
      return e.entries.flatMap((f) => [f.key, f.value])
    case "int":
    case "real":
    case "bool":
    case "null":
    case "string":
    case "var":
    case "result":
    case "raw":
      return []
  }
}
