import { reactiveFootprint } from "../../verify/symbolic-reactive-effects"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"

/** State variables that hold a native element. `bindings` has the tag of each bind:this variable. A component
 * can supply a reactive object instead of a DOM node, so its variable has no tag. */
export const domStorage = async (program: ReactiveProgram, bindings: ReadonlyMap<string, string | undefined>): Promise<ReadonlyMap<string, string>> => {
  const { ts, sf, key, api } = program.bindings
  const result = new Map<string, string>()
  if (!bindings.size) return result
  const reassigned = new Set(program.outsideWrites)
  for (const site of program.callbacks) for (const id of reactiveFootprint(program, site.fn).writes) reassigned.add(id)
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer || !ts.isCallExpression(d.initializer) || (await api(d.initializer.expression)) !== "$state") continue
      const id = await key(d.name),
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
