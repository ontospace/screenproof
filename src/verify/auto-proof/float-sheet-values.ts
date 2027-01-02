// SheetJS 0.20 dense, cached text. A replay receives an ordinary workbook,
// not an XLSX byte stream. Every value is re-read from the actual heap at
// each call. No user getters, formatter hooks, sparse cells or data views.
import { concreteValue, nullish, num, textValue, type FloatModel, type FlowState, type Value } from "./float-model"
import { constOf, literal } from "./float-terms"

const plain = (s: FlowState, v: Value | undefined, kind: "record" | "array") => {
  if (v?.kind !== "ref" || constOf(nullish(v)) !== false) return
  const o = s.heap.get(v.id)
  if (
    !o ||
    o.kind !== kind ||
    o.external ||
    o.classObject ||
    o.namespace ||
    o.openFields ||
    o.getters?.size ||
    // A record literal initializes its exact own fields with setProperty.
    // Read those current fields, including any subsequent exact writes.
    (kind === "array" && o.written) ||
    o.computed?.length ||
    o.view ||
    o.epoch ||
    o.typedArrayKind
  )
    return
  return o
}
const box = (s: FlowState, v: Value | undefined, ...keys: string[]) => {
  const fields = plain(s, v, "record")?.fields
  if (fields?.size === keys.length && keys.every((k) => fields.has(k))) return fields
}
const row = (s: FlowState, v: Value | undefined) => {
  const seq = plain(s, v, "array")
  if (!seq?.length || constOf(seq.dense) !== true || seq.fields.size !== constOf(seq.length)) return
  return seq.fields
}
const text = (s: FlowState, v: Value | undefined) => {
  const cell = box(s, v, "t", "v", "w")
  if (!cell || concreteValue(cell.get("t")!) !== "s") return
  const raw = concreteValue(cell.get("v")!)
  if (typeof raw === "string" && concreteValue(cell.get("w")!) === raw) return textValue(raw)
}
const coordinate = (s: FlowState, v?: Value) => {
  const fields = box(s, v, "r", "c")
  if (!fields) return
  const r = concreteValue(fields.get("r")!),
    c = concreteValue(fields.get("c")!)
  if (typeof r === "number" && Number.isSafeInteger(r) && r >= 0 && typeof c === "number" && Number.isSafeInteger(c) && c >= 0) return { r, c }
}

const extent = (arg: Value) => {
  const ref = concreteValue(arg)
  if (typeof ref !== "string") return
  // The precisely modeled domain starts at A1 and fits Excel's sheet grid.
  const end = /^A1(?::([A-Z]{1,3})([1-9][0-9]*))?$/u.exec(ref)
  if (!end || end[0] !== ref) return
  let col = 0
  for (const ch of end[1] ?? "A") col = 26 * col + ch.charCodeAt(0) - 64
  const rows = Number(end[2] ?? "1")
  if (rows <= 1048576 && col <= 16384) return { r: rows - 1, c: col - 1 }
}
const record = (m: FloatModel, s: FlowState, data: Record<string, Value>) => m.allocate(s, "record", "SheetJS coordinate", { fields: new Map(Object.entries(data)) })
const list = (m: FloatModel, s: FlowState, values: Value[]) =>
  m.allocate(s, "array", "SheetJS array", { length: literal(values.length), fields: new Map(values.map((v, i) => [String(i), v])) })

export const sheetResult = (m: FloatModel, s: FlowState, op: string, args: readonly Value[]): Value | undefined => {
  const [first, options] = args
  if (!first) return
  if (op === "format_cell" && args.length === 1) return text(s, first)
  if (op === "decode_range" && args.length === 1) {
    const end = extent(first)
    if (!end) return
    return record(m, s, { s: record(m, s, { r: num(0), c: num(0) }), e: record(m, s, { r: num(end.r), c: num(end.c) }) })
  }
  if (op !== "sheet_to_json" || args.length !== 2) return
  const config = box(s, options, "header", "raw", "defval", "blankrows", "range")
  if (
    !config ||
    concreteValue(config.get("header")!) !== 1 ||
    concreteValue(config.get("raw")!) !== false ||
    concreteValue(config.get("defval")!) !== "" ||
    concreteValue(config.get("blankrows")!) !== true
  )
    return
  const range = box(s, config.get("range"), "s", "e")
  const from = coordinate(s, range?.get("s")),
    to = coordinate(s, range?.get("e"))
  const sheet = box(s, first, "!ref", "!data")
  if (!sheet || !from || !to || to.r < from.r || to.c < from.c) return
  const rect = extent(sheet.get("!ref")!)
  const data = row(s, sheet.get("!data"))
  if (!rect || !data || rect.r + 1 !== data.size || to.r > rect.r || to.c > rect.c) return
  const rows: Value[] = []
  for (let i = from.r; i <= to.r; i++) {
    const cells = row(s, data.get(String(i)))
    if (!cells || rect.c + 1 !== cells.size) return
    const fields: Value[] = []
    for (let j = from.c; j <= to.c; j++) {
      const val = text(s, cells.get(String(j)))
      if (!val) return
      fields.push(val)
    }
    rows.push(list(m, s, fields))
  }
  return list(m, s, rows)
}

export const localeResult = (m: FloatModel, s: FlowState, args: readonly Value[]) => {
  const tag = args.length === 1 && args[0] && concreteValue(args[0])
  if (typeof tag !== "string") return
  let normalized: string[]
  try {
    normalized = Intl.getCanonicalLocales(tag)
  } catch {
    return
  }
  const assumption = "This result assumes that Intl.getCanonicalLocales(" + JSON.stringify(tag) + ") returns " + JSON.stringify(normalized) + " as on the verifier host."
  if (!s.notes.includes(assumption)) s.notes.push(assumption)
  return list(m, s, normalized.map(textValue))
}
