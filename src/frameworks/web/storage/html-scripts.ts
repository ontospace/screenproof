/** Read offsets for raw-text script nodes already validated by the HTML tree reader. */
export const scriptBodies = (source: string): readonly { readonly start: number; readonly text: string }[] => {
  const lower = source.toLowerCase()
  const scripts: { start: number; text: string }[] = []
  const raw = new Set(["script", "style", "textarea", "title", "xmp", "plaintext"])
  let cursor = 0
  while (cursor < source.length) {
    const a = lower.indexOf("<", cursor)
    if (a === -1) break
    if (lower.startsWith("<!--", a)) {
      const close = lower.indexOf("-->", a + 4)
      if (close === -1) break
      cursor = close + 3
      continue
    }
    let tagEnd = a + 1
    while (tagEnd < lower.length && lower[tagEnd]! >= "a" && lower[tagEnd]! <= "z") tagEnd += 1
    const tag = lower.slice(a + 1, tagEnd)
    let quote: string | undefined
    let end = tagEnd
    while (end < source.length) {
      const char = source[end]!
      if (quote !== undefined) {
        if (char === quote) quote = undefined
      } else if (char === '"' || char === "'") quote = char
      else if (char === ">") break
      end += 1
    }
    cursor = end + 1
    if (!raw.has(tag)) continue
    const start = cursor
    while (cursor < source.length) {
      const close = lower.indexOf("</" + tag, cursor)
      if (close === -1) return scripts
      let after = close + tag.length + 2
      while (after < source.length && [" ", "\t", "\n", "\r", "\f"].includes(source[after]!)) after += 1
      cursor = close + tag.length + 2
      if (source[after] !== ">") continue
      if (tag === "script") scripts.push({ start, text: source.slice(start, close) })
      cursor = after + 1
      break
    }
  }
  return scripts
}

export const atDocumentOffset = (source: string, start: number, body: string): string => {
  // Preserve every line and UTF-16 column while presenting only script text
  // to the TypeScript parser.
  const blank: string[] = []
  for (let position = 0; position < start; position += 1) {
    const char = source[position]!
    blank.push(char === "\r" || char === "\n" || char === "\u2028" || char === "\u2029" ? char : " ")
  }
  return blank.join("") + body
}
