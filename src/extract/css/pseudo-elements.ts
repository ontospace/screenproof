// Elements that can have the box of a pseudo-element. A pseudo-element rule never styles the element itself.
import { printSelector } from "../../lang/css/selector"
import type { CssSelector } from "../../lang/css/model"
import type { DocumentElement } from "./document"

/** False when the element has no box for this pseudo-element. */
export type PseudoHost = (node: DocumentElement) => boolean

const typed =
  (...types: readonly string[]): PseudoHost =>
  (node) =>
    node.tag === "input" && types.includes(node.attributes.get("type")?.toLowerCase() ?? "text")

const temporal = typed("date", "time", "datetime-local", "month", "week")
const withPlaceholder: PseudoHost = (node) => node.attributes.has("placeholder") && (node.tag === "input" || node.tag === "textarea")
const quoted: PseudoHost = (node) => node.tag === "q"

/** Pseudo-elements that the browser creates only inside one kind of control. */
const controls: ReadonlyMap<string, PseudoHost> = new Map([
  ["placeholder", withPlaceholder],
  ["-moz-placeholder", withPlaceholder],
  ["-webkit-input-placeholder", withPlaceholder],
  ["file-selector-button", typed("file")],
  ["-webkit-file-upload-button", typed("file")],
  ["-webkit-search-decoration", typed("search")],
  ["-webkit-search-cancel-button", typed("search")],
  ["-webkit-inner-spin-button", typed("number", "date", "time", "datetime-local", "month", "week")],
  ["-webkit-outer-spin-button", typed("number", "date", "time", "datetime-local", "month", "week")],
  // An input with a `list` attribute also has this indicator.
  ["-webkit-calendar-picker-indicator", (node) => temporal(node) || (node.tag === "input" && node.attributes.has("list"))],
  ["-webkit-date-and-time-value", temporal],
  ["-webkit-datetime-edit", temporal],
  ...["fields-wrapper", "year-field", "month-field", "day-field", "hour-field", "minute-field", "second-field", "millisecond-field", "meridiem-field"].map(
    (part) => [`-webkit-datetime-edit-${part}`, temporal] as const
  ),
  ["backdrop", (node) => node.tag === "dialog" || node.attributes.has("popover")],
])

/** Name of the pseudo-element that the selector styles. */
export const pseudoElementOf = ({ components }: CssSelector): string | undefined => {
  const start = components.findLastIndex(({ type }) => type === "combinator") + 1
  const found = components.slice(start).find(({ type }) => type === "pseudo-element")
  return found === undefined ? undefined : printSelector([found]).slice(2).toLowerCase()
}

/** `generated` tells if a rule of the stylesheets sets `content`. Without it, only quotations have a `::before` or `::after` box. */
export const pseudoHost = (name: string, generated: boolean): PseudoHost => {
  if ((name === "before" || name === "after") && !generated) return quoted
  return controls.get(name) ?? (() => true)
}
