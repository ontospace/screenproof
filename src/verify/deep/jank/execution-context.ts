import type { DataflowProgram } from "../../ts-dataflow/index"
import { type ExecutionContext } from "./execution-values"
import { MAX_PATHS, executeFunction, executeIterator } from "./execution"

export const LAYOUT_ITEM_BOUND = 3

export const STANDARD_EVENTS = new Set(["scroll", "wheel", "touchmove", "touchstart", "mousemove", "pointermove", "resize"])

export const JSX_EVENTS = new Map([
  ["onScroll", "scroll"],
  ["onWheel", "wheel"],
  ["onTouchMove", "touchmove"],
  ["onTouchStart", "touchstart"],
  ["onMouseMove", "mousemove"],
  ["onPointerMove", "pointermove"],
  ["onResize", "resize"],
])

export const newExecution = (program: DataflowProgram, itemCount: number, signal?: AbortSignal, maxSteps = 8000): ExecutionContext => {
  const ctx: ExecutionContext = {
    program,
    itemCount,
    maxSteps,
    maxPaths: MAX_PATHS,
    signal,
    nextId: 0,
    truncated: false,
    work: 0,
    observedCardinality: false,
    execFunction: async (state, fn, args) => await executeFunction(ctx, state, fn, args),
    iterateCall: async (state, node, callee, args) => await executeIterator(ctx, state, node, callee, args),
  }
  return ctx
}
