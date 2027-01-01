import type { Expression, Node, SourceFile } from "typescript"
import type { Model, Path, State, Value } from "./model"

export interface Execution {
  readonly model: Model
  evaluate(state: State, node: Expression): Path[]
  invoke(state: State, callee: Value, args: readonly Value[], at: Node, receiver?: Value): Path[]
  load(state: State, file: SourceFile): Path[]
  render(state: State, value: Value, at: Node, depth?: number): void
}
