import type { VcCache } from "../../cache"

export interface ConcurrencySmtOptions {
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export type SmtModelMap = ReadonlyMap<string, number>

/** Parse integer bindings from a Z3 / Bayleaf `(get-model)` S-expression block. */
export const parseSmtIntModel = (model: string | undefined): SmtModelMap => {
  const out = new Map<string, number>()
  if (model === undefined || model.length === 0) return out
  const negRe = /\(define-fun\s+([A-Za-z_][\w-]*)\s*\(\s*\)\s*Int\s+\(\s*-\s+(\d+)\s*\)\s*\)/g
  let m = negRe.exec(model)
  while (m !== null) {
    const name = m[1]
    const digits = m[2]
    if (name !== undefined && digits !== undefined) out.set(name, -Number(digits))
    m = negRe.exec(model)
  }
  const posRe = /\(define-fun\s+([A-Za-z_][\w-]*)\s*\(\s*\)\s*Int\s+(\d+)\s*\)/g
  m = posRe.exec(model)
  while (m !== null) {
    const name = m[1]
    const digits = m[2]
    if (name !== undefined && digits !== undefined && !out.has(name)) out.set(name, Number(digits))
    m = posRe.exec(model)
  }
  return out
}
