import { printSmtNode, readSmtModel, readSmtTerm, smtBits, type SmtNode } from "../smt-output"

export const FP_TEXT_SORT = "(Seq (_ BitVec 16))"
const emptyText = "(as seq.empty " + FP_TEXT_SORT + ")"

/** Encode code units directly, including lone surrogates and embedded NULs. */
export const utf16Term = (value: string): string => {
  if (value.length === 0) return emptyText
  const units = Array.from({ length: value.length }, (_, i) => "(seq.unit #x" + value.charCodeAt(i).toString(16).padStart(4, "0") + ")")
  return units.length === 1 ? units[0]! : "(seq.++ " + units.join(" ") + ")"
}

/** Only materialize concrete solver sequences with the declared unit width.
 * An unsupported model term cannot supply a replay binding. */
const decodeUnits = (term: SmtNode): string | undefined => {
  const units: number[] = []
  const visit = (node: SmtNode, depth: number): boolean => {
    if (depth > 128 || units.length > 65_536 || node.kind !== "list") return false
    const [head, ...args] = node.items
    const operator = head?.kind === "atom" ? head.text : undefined
    if (operator === "as") return printSmtNode(node) === emptyText
    if (operator === "seq.++") return args.length >= 2 && args.every((part) => visit(part, depth + 1))
    const unit = operator === "seq.unit" && args.length === 1 ? smtBits(args[0], 16) : undefined
    if (unit === undefined) return false
    units.push(Number(unit))
    return true
  }
  if (!visit(term, 0) || units.length > 65_536) return undefined
  return units.map((unit) => String.fromCharCode(unit)).join("")
}

export const decodeFpText = (value: string): string | undefined => {
  const term = readSmtTerm(value)
  return term === undefined ? undefined : decodeUnits(term)
}

export const readFpTextBindings = (model: string, prefix: string): Map<string, string> => {
  const bindings = new Map<string, string>()
  for (const [name, { sort, value }] of readSmtModel(model) ?? []) {
    const text = name.startsWith(prefix) && sort === FP_TEXT_SORT ? decodeUnits(value) : undefined
    if (text !== undefined) bindings.set(name.slice(prefix.length), text)
  }
  return bindings
}
