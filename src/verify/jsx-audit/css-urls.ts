import { lightning } from "../../lang/html/lightning"

export interface AssetUrl {
  readonly value: string
  readonly offset: number
}

/** UTF-16 offset of each line start, for the line terminators of the CSS syntax. */
const lineStarts = (text: string): readonly number[] => {
  const starts = [0]
  for (const { index, 0: terminator } of text.matchAll(/\r\n|[\n\r\f]/g)) starts.push(index + terminator.length)
  return starts
}

const visit = (text: string, inline: boolean): readonly AssetUrl[] | undefined => {
  const css = lightning()
  if (!css) return undefined
  const starts = lineStarts(text)
  const urls: AssetUrl[] = []
  // Url positions count lines from 1, rule positions count them from 0. Both count columns from 1.
  const add = (value: string, line: number, column: number): void => void urls.push({ value, offset: (starts[line] ?? 0) + column - 1 })
  const code = new TextEncoder().encode(text)
  const Url = (url: { readonly url: string; readonly loc: { readonly line: number; readonly column: number } }): void => add(url.url, url.loc.line - 1, url.loc.column)
  try {
    if (inline) css.transformStyleAttribute({ filename: "inline.css", code, errorRecovery: true, visitor: { Url } })
    else
      css.transform({
        filename: "asset.css",
        code,
        errorRecovery: true,
        visitor: { Url, Rule: { import: ({ value }) => add(value.url, value.loc.line, value.loc.column) } },
      })
  } catch {
    return undefined
  }
  return urls.sort((a, b) => a.offset - b.offset)
}

/** The url() and @import operands of a stylesheet, or undefined when the parser rejects the sheet. */
export const cssUrls = (text: string): readonly AssetUrl[] | undefined => visit(text, false)

/** The url() operands of a style attribute value. */
export const styleAttributeUrls = (text: string): readonly AssetUrl[] | undefined => visit(text, true)
