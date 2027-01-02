/** Script bodies in tree order, one for each script element of the document model. */
export { htmlScriptBodies as scriptBodies } from "../../../lang/html/parse"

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
