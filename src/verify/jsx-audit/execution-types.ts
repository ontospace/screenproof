import type { Expression, Node, SourceFile } from "../../lang/ts"
import type { Model, Path, State, Value } from "./model"

export interface Execution {
  readonly model: Model
  evaluate(state: State, node: Expression): Promise<Path[]>
  invoke(state: State, callee: Value, args: readonly Value[], at: Node, receiver?: Value): Promise<Path[]>
  load(state: State, file: SourceFile): Promise<Path[]>
  render(state: State, value: Value, at: Node, depth?: number): Promise<void>
}
