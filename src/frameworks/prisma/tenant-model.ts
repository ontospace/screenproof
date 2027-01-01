// Tenant checks compare the actual Prisma WHERE to a foreign row. The anchor
// specifies the tenant value supplied to this operation; authorization of that
// value belongs to the caller. Undefined input values can erase a predicate.
import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import type { ExtractCtx, PrismaCall } from "./extract-helpers"
import { lookupPredicate, predicateFields, prismaKey, prismaObject, UnmodeledPrisma } from "./race-keys"
import type { KeyPredicate, RaceKey } from "./race-terms"
import type { PrismaModelSchema } from "./schema"

export interface TenantModel {
  readonly where: KeyPredicate
  readonly fields: readonly string[]
  readonly ownerField: string
  readonly anchor?: RaceKey
  readonly optional: ReadonlySet<string>
}
const anchorOf = (where: KeyPredicate, tenants: readonly string[]): { readonly field: string; readonly value: RaceKey } | undefined => {
  if (where.kind === "equal") return tenants.includes(where.field) && where.value.kind !== "undefined" ? { field: where.field, value: where.value } : undefined
  if (where.kind === "not") return undefined
  for (const part of where.args) {
    const anchor = anchorOf(part, tenants)
    if (anchor !== undefined) return anchor
  }
  return undefined
}

export const lowerTenantModel = async (ctx: ExtractCtx, call: PrismaCall, model: PrismaModelSchema): Promise<TenantModel | string> => {
  const prog = ctx.prog
  if (prog === undefined) return "no type-checked program for Prisma WHERE"
  const optional = new Set<string>()
  try {
    const arg = await prismaObject(prog, call.node.arguments[0])
    const lowerValue = async (v: TsExpression): Promise<RaceKey> => {
      const key = await prismaKey(prog, v)
      if (key.kind === "binding") {
        const t = await prog.checker.getTypeAtLocation(unwrapExpr(ctx.ts, v))
        const types = t.isUnion() ? t.types : [t]
        const undefinedMask = ctx.ts.TypeFlags.Undefined | ctx.ts.TypeFlags.Void | ctx.ts.TypeFlags.Any | ctx.ts.TypeFlags.Unknown | ctx.ts.TypeFlags.TypeParameter
        if (types.some((type) => (type.flags & undefinedMask) !== 0)) optional.add(key.key)
      }
      return key
    }
    const where = await lookupPredicate(prog, arg.get("where"), lowerValue, model)
    const anchor = anchorOf(where, model.tenantFields)
    const ownerField = anchor?.field ?? model.tenantFields[0]!
    return { where, fields: [...new Set([ownerField, ...predicateFields(where)])], ownerField, ...(anchor !== undefined ? { anchor: anchor.value } : {}), optional }
  } catch (error) {
    if (error instanceof UnmodeledPrisma) return error.message
    throw error
  }
}
