import type { ConstructorDeclaration } from "../../lang/ts/index"
import { symbolCell, type FloatModel, type FlowState, type Value } from "./float-model"
import { classAt, parameterProperty } from "./float-classes"

export const classParameterProperties = async (m: FloatModel, s: FlowState, fn: ConstructorDeclaration, receiver: Value | undefined): Promise<void> => {
  if (receiver?.kind !== "ref" || !classAt(s, receiver)) return
  for (const p of fn.parameters) {
    if (!parameterProperty(m, p) || !m.ts.isIdentifier(p.name)) continue
    const key = await symbolCell(m, p.name)
    const item = key !== undefined ? s.cells.get(key) : undefined
    if (item) s.heap.edit(receiver.id).fields.set(p.name.text, item)
    else s.gaps.add("unresolved constructor parameter property")
  }
}
