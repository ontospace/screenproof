import type { CallNode, FloatModel, ObSpec, Obligation } from "./float-model"

const projects = (spec: ObSpec) => spec.code === "ts/div-by-zero" || spec.code === "ts/bounds-out-of-range"

// Non-local safety snapshots can only reach a selected caller through
// an active projection. All effects still flow through the full store.
// Ranking analysis leaves selectedFiles unset and uses every dependent.
export const retainsSnapshot = (m: FloatModel, spec: ObSpec) => !m.selectedFiles || m.selectedFiles.has(spec.node.getSourceFile()) || (m.projectingCall && projects(spec))

export const projectCall = (m: FloatModel, call: CallNode, before: number, enclosing: boolean) => {
  // The outermost selected call owns all nested foreign snapshots.
  // Project them in execution order before releasing them. A nested
  // selected call can still share the same witness with its caller.
  const end = m.obligations.length
  let write = before
  const projections: Obligation[] = []
  for (let i = before; i < end; i++) {
    const o = m.obligations[i]!
    const source = o.node.getSourceFile()
    if (enclosing || !m.selectedFiles || m.selectedFiles.has(source)) m.obligations[write++] = o
    if (o.callerOnly || source === call.getSourceFile() || !projects(o)) continue
    projections.push({ ...o, node: call, callerOnly: true as const, message: `Call \`${call.getText()}\` reaches \`${o.node.getText()}\`: ${o.message}` })
  }
  m.obligations.length = write
  for (const o of projections) m.obligations.push(o)
}
