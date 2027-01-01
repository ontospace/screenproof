import type { TsModule } from "../../verify/ast-utils"
import { reactiveFootprint } from "../../verify/symbolic-reactive-effects"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"

// Read bind:this as a template store. Ignore strings and nested expressions
// when finding tag boundaries, then use the JSX parser for attribute values.
// A capitalized component can supply a reactive object instead of a DOM node.
const templateBindings = (ts: TsModule, code: string) => {
  const tags = new Map<string, string | undefined>()
  const body = code.replace(/<!--[\s\S]*?-->|<(script|style)\b[^>]*>[\s\S]*?<\/\1\s*>/gi, "")
  let pos = 0
  const span = (close: string) => {
    while (pos < body.length) {
      const c = body[pos++]
      if (c === close) return
      if (close === ">" || close === "}") {
        if (c === "{") span("}")
        if (c === "'" || c === '"' || c === "`") span(c)
      } else if (c === "\\") pos++
    }
  }
  while (pos < body.length) {
    const start = pos
    const c = body[pos++]
    if (c === "{") {
      span("}")
      continue
    }
    if (c !== "<" || !/[a-zA-Z]/.test(body[pos] ?? "")) continue
    span(">")
    const text = body.slice(start, pos)
    if (!text.includes("bind:this")) continue
    const file = ts.createSourceFile("binding.tsx", text.replace(/\/?\s*>$/, "/>"), ts.ScriptTarget.Latest, true, ts.ScriptKind.TSX)
    const stmt = file.statements[0]
    if (!stmt || !ts.isExpressionStatement(stmt) || !ts.isJsxSelfClosingElement(stmt.expression)) continue
    const tag = stmt.expression.tagName.getText()
    for (const attr of stmt.expression.attributes.properties) {
      if (!ts.isJsxAttribute(attr) || attr.name.getText() !== "bind:this") continue
      const init = attr.initializer
      if (!init || !ts.isJsxExpression(init) || !init.expression || !ts.isIdentifier(init.expression)) continue
      const name = init.expression.text
      tags.set(name, tags.has(name) || !/^[a-z][a-z0-9]*$/.test(tag) ? undefined : tag)
    }
  }
  return tags
}

export const domStorage = (program: ReactiveProgram, source: string): ReadonlyMap<string, string> => {
  const { ts, sf, key, api } = program.bindings
  const bindings = templateBindings(ts, source)
  const result = new Map<string, string>()
  if (!bindings.size) return result
  const reassigned = new Set(program.outsideWrites)
  for (const site of program.callbacks) for (const id of reactiveFootprint(program, site.fn).writes) reassigned.add(id)
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer || !ts.isCallExpression(d.initializer) || api(d.initializer.expression) !== "$state") continue
      const id = key(d.name),
        tag = bindings.get(d.name.text)
      if (!id || !tag || reassigned.has(id)) continue
      const initial = program.cells.get(id)?.initial
      // With no other reaching definition, each value is initially absent
      // or comes from the native binding. Detaching sets it back to null.
      if (initial?.kind === "literal" && initial.value == null) result.set(id, tag)
    }
  }
  return result
}
