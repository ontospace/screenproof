/** Insert the implicit HTML document containers used by the supported tree
 * builder. Keep original source lines and preserve the head/body insertion
 * boundary for scripts, stylesheets, metadata and the first content token. */
export const documentContainers = (source: string): string => {
  const doctype = /^[\t\n\f\r ]*<!doctype[\t\n\f\r ]+html[\t\n\f\r ]*>/i.exec(source)
  if (doctype === null) return source
  const before = doctype[0]
  let text = source.slice(before.length)
  const html = opening(text, "html")
  const root = html ?? "<html>"
  if (html !== undefined) text = text.slice(html.length)
  const close = /<\/html[\t\n\f\r ]*>([\t\n\f\r ]*)$/i.exec(text)
  const tail = close?.[0] ?? "</html>"
  if (close !== null) text = text.slice(0, close.index)
  let head = opening(text, "head")
  if (head !== undefined) {
    const end = closing(text, "head", head.length)
    if (end === undefined) return source
    head = text.slice(0, end)
    text = text.slice(end)
  } else {
    const end = implicitHeadEnd(text)
    head = "<head>" + text.slice(0, end) + "</head>"
    text = text.slice(end)
  }
  const body = opening(text, "body")
  const endBody = /<\/body[\t\n\f\r ]*>([\t\n\f\r ]*)$/i.test(text)
  return before + root + head + (body === undefined ? "<body>" : "") + text + (endBody ? "" : "</body>") + tail
}

const prefix = (source: string): number => /^(?:[\t\n\f\r ]+|<!--[\s\S]*?-->)*/.exec(source)?.[0].length ?? 0

const tagAt = (source: string, at: number): { readonly tag: string; readonly end: number } | undefined => {
  const token = /^<([a-z][a-z0-9:-]*)(?=[\t\n\f\r />])(?:"[^"]*"|'[^']*'|[^'">])*>/i.exec(source.slice(at))
  return token === null ? undefined : { tag: token[1]!.toLowerCase(), end: at + token[0].length }
}

const opening = (source: string, expected: string): string | undefined => {
  const parsed = tagAt(source, prefix(source))
  return parsed?.tag === expected ? source.slice(0, parsed.end) : undefined
}

const closing = (source: string, name: string, at: number): number | undefined => {
  const end = new RegExp(`</${name}[\\t\\n\\f\\r ]*>`, "gi")
  end.lastIndex = at
  return end.exec(source) === null ? undefined : end.lastIndex
}

const implicitHeadEnd = (source: string): number => {
  const voidHead = new Set(["base", "basefont", "bgsound", "link", "meta"])
  const rawHead = new Set(["script", "style", "title", "noframes"])
  let consumed = prefix(source)
  for (;;) {
    const tag = tagAt(source, consumed)
    if (tag === undefined) return consumed
    if (voidHead.has(tag.tag)) {
      consumed = tag.end
    } else if (rawHead.has(tag.tag)) {
      const end = closing(source, tag.tag, tag.end)
      if (end === undefined) return consumed
      consumed = end
    } else return consumed
    consumed += prefix(source.slice(consumed))
  }
}
