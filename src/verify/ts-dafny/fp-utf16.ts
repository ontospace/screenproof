import { readSexpForm, readSmtConstantForms } from "../float-bindings"

export const FP_TEXT_SORT = "(Seq (_ BitVec 16))"
const emptyText = "(as seq.empty " + FP_TEXT_SORT + ")"

/** Encode code units directly, including lone surrogates and embedded NULs. */
export const utf16Term = (value: string): string => {
  if (value.length === 0) return emptyText
  const units = Array.from({ length: value.length }, (_, i) => "(seq.unit #x" + value.charCodeAt(i).toString(16).padStart(4, "0") + ")")
  return units.length === 1 ? units[0]! : "(seq.++ " + units.join(" ") + ")"
}

const partsOf = (value: string): string[] | undefined => {
  if (!value.startsWith("(") || !value.endsWith(")")) return undefined
  const body = value.slice(1, -1).trimEnd()
  const result: string[] = []
  for (let offset = 0; offset < body.length;) {
    const item = readSexpForm(body, offset)
    if (!item?.text || item.end <= offset) return undefined
    result.push(item.text)
    offset = item.end
  }
  return result
}

const codeUnit = (value: string): number | undefined => {
  if (/^#x[\da-f]{4}$/i.test(value)) return Number.parseInt(value.slice(2), 16)
  if (/^#b[01]{16}$/.test(value)) return Number.parseInt(value.slice(2), 2)
  const decimal = /^\(_\s+bv(\d{1,5})\s+16\)$/.exec(value)
  const unit = decimal ? Number(decimal[1]) : undefined
  return unit !== undefined && unit <= 0xffff ? unit : undefined
}

/** Only materialize concrete solver sequences with the declared unit width.
 * An unsupported model term cannot supply a replay binding. */
export const decodeFpText = (value: string): string | undefined => {
  const units: number[] = []
  const visit = (text: string, depth: number): boolean => {
    if (depth > 128 || units.length > 65_536) return false
    const [head, ...args] = partsOf(text) ?? []
    if (head === "as") return args.length === 2 && args[0] === "seq.empty" && args[1]?.replace(/\s+/g, " ") === FP_TEXT_SORT
    if (head === "seq.++") return args.length >= 2 && args.every((part) => visit(part, depth + 1))
    if (head !== "seq.unit" || args.length !== 1) return false
    const unit = codeUnit(args[0]!)
    if (unit === undefined) return false
    units.push(unit)
    return true
  }
  if (!visit(value, 0) || units.length > 65_536) return undefined
  return units.map((unit) => String.fromCharCode(unit)).join("")
}

export const readFpTextBindings = (model: string, prefix: string): Map<string, string> => {
  const bindings = new Map<string, string>()
  for (const [name, sort, term] of readSmtConstantForms(model, prefix)) {
    if (sort.replace(/\s+/g, " ") !== FP_TEXT_SORT) continue
    const value = decodeFpText(term)
    if (value !== undefined) bindings.set(name, value)
  }
  return bindings
}
