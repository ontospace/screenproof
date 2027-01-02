// TypeScript emits a mutable record before the first initializer. A number
// also writes a reverse key. Equal numbers therefore keep the last name.
import type { EnumDeclaration } from "../../lang/ts"
import { flatMapAsync } from "../../lang/ts/async"
import { evaluate, one, type ExprHost } from "./float-expr"
import { num, symbolCell, textValue, type FlowState, type Flow, type Frame } from "./float-model"
import { compress } from "./float-summary"
import { setProperty } from "./float-collections"
import { literalKey } from "./float-records"
import { constOf } from "./float-terms"

export const runEnum = async (host: ExprHost, node: EnumDeclaration, state: FlowState, frame?: Frame): Promise<Flow[]> => {
  const { model: m } = host
  const { ts, prog } = m
  const cell = await symbolCell(m, node.name)
  const symbol = await prog.symbolOf(node.name)
  if (!cell || symbol?.declarations?.length !== 1) state.gaps.add("merged or unresolved runtime enum declaration")
  const target = m.allocate(state, "record", node.name.text)
  if (cell) state.cells.set(cell, target)
  let exits: Flow[] = [{ completion: "next", state }]
  for (const member of node.members) {
    const name = ts.isIdentifier(member.name) || ts.isStringLiteralLike(member.name) ? member.name.text : undefined
    const constant = await prog.checker.getConstantValue(member)
    const values = await flatMapAsync(exits, async (path): Promise<Flow[]> => {
      if (path.completion !== "next") return [path]
      const s = path.state
      if (name === undefined || name === "__proto__") s.gaps.add("runtime enum needs a dynamic property definition")
      // The emitter substitutes constant members, including implicit numbers.
      // A computed member instead evaluates in the live lexical environment.
      const results =
        typeof constant === "number" || typeof constant === "string"
          ? await one(s, typeof constant === "number" ? num(constant) : textValue(constant))
          : member.initializer
            ? await evaluate(host, member.initializer, s, frame)
            : await one(s, m.unknown("unresolved implicit enum member"))
      const completed: Flow[] = []
      for (const result of results) {
        const { state: at, value: item } = result
        if (result.thrown) {
          completed.push({ state: at, completion: "throw", value: item })
          continue
        }
        if (name !== undefined && name !== "__proto__") {
          if (!constOf(await setProperty(m, at, target, name, item))) at.gaps.add("runtime enum destination cannot be written")
          if (typeof constant !== "string") {
            const key = item.kind === "number" ? literalKey(item) : undefined
            if (key === undefined || !constOf(await setProperty(m, at, target, key, textValue(name)))) at.gaps.add("runtime enum reverse mapping is unresolved")
          }
        }
        completed.push({ state: at, completion: "next" })
      }
      return completed
    })
    exits = compress(m, values)
  }
  return exits
}
