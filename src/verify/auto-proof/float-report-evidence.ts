import type { Obligation } from "./float-model"
import { witnessText, type FpDecision } from "./float-solver"
import { evalTerm, type Scalar } from "./float-terms"

const printValue = (v: Scalar): string => (Object.is(v, -0) ? "-0" : String(v))
export const witnessFor = (o: Obligation, d: FpDecision): string | undefined => {
  const text: string[] = []
  const inputs = witnessText(d.witness)
  if (inputs !== undefined) text.push(inputs)
  text.push(...o.state.notes)
  const model = new Map([...(d.witness ?? [])].map(([symbol, scalar]) => [symbol.id, scalar]))
  const labels = new Set([...(d.witness ?? [])].map(([symbol]) => symbol.label))
  for (const [key, node] of Object.entries(o.witness ?? {})) {
    const v = evalTerm(node, model)
    if (v !== undefined && !labels.has(key)) text.push(`${key} = ${printValue(v)}`)
  }
  return text.length > 0 ? text.join(", ") : undefined
}

export const indexedMessage = (o: Obligation, d: FpDecision): string => {
  if (o.code !== "ts/bounds-out-of-range" || o.witness?.index === undefined) return o.message
  const model = new Map([...(d.witness ?? [])].map(([symbol, scalar]) => [symbol.id, scalar]))
  const index = evalTerm(o.witness.index, model)
  const length = Object.entries(o.witness).find(([key]) => key.endsWith(".length"))
  if (length !== undefined && index !== undefined && index === evalTerm(length[1], model)) {
    return `Index can reach \`${length[0]}\` (off-by-one) in \`${o.node.getText()}\`.`
  }
  return o.message
}

export const evidenceDetail = (docs: readonly FpDecision[], startupProjection = false): string => {
  const ids = [...new Set(docs.flatMap((d) => (d.digest !== undefined ? [d.digest] : [])))]
  const semantics =
    "Inputs follow their declared types. Collection models assume standard methods and initialized, type-conforming elements unless construction or mutation models holes."
  const projection = docs.some((d) => d.projection === "word-range")
    ? " The floating-point projection uses word ranges and an upper bound on nonnegative inputs that cannot wrap."
    : ""
  const startup = startupProjection ? " The typed function-entry claim is conditional on successful module initialization." : ""
  return ids.length === 0
    ? `Exact JavaScript evaluation of the lowered control flow. ${semantics}${startup}`
    : `Z3 checked JavaScript numeric control flow with ${[...new Set(docs.flatMap((d) => d.encoding ?? d.logic ?? []))].join(" and ")}. Obligation digests: ${ids.join(", ")}. ${semantics}${projection}${startup}`
}

export const solverMeta = (dec: FpDecision) =>
  dec.digest === undefined
    ? undefined
    : {
        logic: dec.logic,
        queryDigest: dec.digest,
        ...(dec.encoding ? { encoding: dec.encoding } : {}),
        ...(dec.projection ? { projection: dec.projection } : {}),
      }

export const witnessMeta = (dec: FpDecision): Readonly<Record<string, unknown>> | undefined => {
  const meta = solverMeta(dec)
  return meta === undefined ? undefined : { ...meta, replay: "lowered JavaScript expressions and path guards" }
}
