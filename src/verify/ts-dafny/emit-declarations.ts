import { dafnySafeName } from "./lower-stmt-helpers"
import { formatIrType } from "./lower-types"
import { PRELUDE_SNIPPETS } from "./prelude-snippets"
import type { IrTypeDecl } from "./types"

export const emitTypeDecl = (d: IrTypeDecl): string => {
  const tp = d.kind !== "opaque" && d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : ""
  switch (d.kind) {
    case "alias":
      return `  type ${d.name}${tp} = ${formatIrType(d.target)}`
    case "record":
      return `  datatype ${d.name}${tp} = ${d.name}(${d.fields.map((f) => `${dafnySafeName(f.name)}: ${formatIrType(f.type)}`).join(", ")})`
    case "datatype":
      return `  datatype ${d.name}${tp} = ${d.variants.map((v) => (v.fields.length > 0 ? `${v.name}(${v.fields.map((f) => `${dafnySafeName(f.name)}: ${formatIrType(f.type)}`).join(", ")})` : v.name)).join(" | ")}`
    case "opaque":
      return `  type ${d.name}`
  }
}

export const expandPrelude = (requested: readonly string[]): readonly string[] => {
  const ordered: string[] = []
  const visited = new Set<string>()
  const add = (name: string): void => {
    if (visited.has(name)) return
    const spec = PRELUDE_SNIPPETS[name]
    if (spec === undefined) return
    visited.add(name)
    for (const dep of spec.deps) add(dep)
    ordered.push(name)
  }
  for (const r of requested) add(r)
  return ordered
}
