import { dafnySafeName } from "./lower-stmt-helpers"
import type { IrExpr, IrField, IrRecordProperty } from "./types"

export const logicalFields = (fields: readonly IrField[]): readonly IrField[] => fields.filter((field) => field.ownKey === undefined)

/** A record selector's Option is its value. The separate Boolean says if
 * the object owns the key, including when the value is explicitly undefined. */
export const fieldLayouts = (variants: readonly (readonly IrField[])[], tag?: string): readonly (readonly IrField[])[] => {
  const seen = new Set(variants.flatMap((fields) => fields.map(({ name }) => dafnySafeName(name))))
  if (tag !== undefined) seen.add(dafnySafeName(tag))
  const flagNames = new Map<string, string>()
  return variants.map((fields) => [
    ...fields,
    ...fields.flatMap((field): IrField[] => {
      if (!field.optional) return []
      let name = flagNames.get(field.name)
      if (name === undefined) {
        name = `spOwn_${dafnySafeName(field.name)}`
        while (seen.has(name)) name += "_"
        seen.add(name)
        flagNames.set(field.name, name)
      }
      return [{ name, type: { kind: "prim", name: "bool" }, ownKey: field.name }]
    }),
  ])
}

export const ownFlag = (fields: readonly IrField[], key: string): IrField | undefined => fields.find((field) => field.ownKey === key)

export const readOwnFlag = (target: IrExpr, flag: IrField): IrExpr => ({ kind: "field", target, field: flag.name, ownKey: flag.ownKey! })

export const ownProperty = (flag: IrField, value: IrExpr): IrRecordProperty => ({ name: flag.name, ownKey: flag.ownKey!, value })

export const owned: IrExpr = { kind: "bool", value: true }
export const unowned: IrExpr = { kind: "bool", value: false }
