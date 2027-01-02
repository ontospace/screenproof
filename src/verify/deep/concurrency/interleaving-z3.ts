import { readSmtModel, smtInteger } from "../../smt-output"
import type { VcCache } from "../../cache"

export interface ConcurrencySmtOptions {
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export type SmtModelMap = ReadonlyMap<string, number>

/** Integer bindings of a `(get-model)` response. An unreadable model has no bindings. */
export const parseSmtIntModel = (model: string | undefined): SmtModelMap => {
  const out = new Map<string, number>()
  for (const [name, { sort, value }] of readSmtModel(model) ?? []) {
    const integer = sort === "Int" ? smtInteger(value) : undefined
    if (integer !== undefined) out.set(name, Number(integer))
  }
  return out
}
