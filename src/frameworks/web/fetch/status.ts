import type { Node } from "../../../lang/ts"
import { STATUS, term, units } from "./model"
import type { FetchHost } from "./host"
import type { BodyValue } from "./stream-values"

const whitespace = new Set([9, 10, 13, 32])

/** Invalid JSON prefixes witness a real decoder rejection without treating a
 * non-OK status or a response Content-Type as a JSON parser result. */
export const statusJsonPrefix = (host: FetchHost, body: BodyValue, bytes: Uint8Array, text: string, site: Node): void => {
  if (body.role !== "Response" || body.status < 400 || host.network.uncertain.has(body) || !host.active.has(STATUS)) return
  let skipped = 0
  while (skipped < text.length && whitespace.has(text.charCodeAt(skipped))) skipped += 1
  const prefix = text.slice(skipped, skipped + 5)
  host.emit({
    rule: STATUS,
    node: site,
    property: "The reached non-success response body starts with a valid JSON token.",
    proposition: term("JsonDocumentStart", units(prefix)),
    violation: "This reached non-success response cannot start a JSON document. The JSON read rejects on its concrete body.",
    evidence: { response: body.id, filter: body.filter, status: body.status, leadingWhitespace: skipped, prefix, byteLength: bytes.length },
    replay: async () => {
      try {
        await new globalThis.Response(bytes.slice(), { status: body.status }).json()
      } catch (error) {
        if (!(error instanceof SyntaxError)) return undefined
        return { error: error.name, status: body.status, leadingWhitespace: skipped, prefix }
      }
      return undefined
    },
  })
}
