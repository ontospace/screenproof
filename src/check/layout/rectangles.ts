import { lAdd, lConst, linearConstraint, type LinearConstraint, type LinearExpr } from "./constraints"

export interface Rectangle<T> {
  readonly x: T
  readonly y: T
  readonly width: T
  readonly height: T
}

export const affineRectangle = (box: Rectangle<number>): Rectangle<LinearExpr> => ({ x: lConst(box.x), y: lConst(box.y), width: lConst(box.width), height: lConst(box.height) })

export const endX = (box: Rectangle<LinearExpr>): LinearExpr => lAdd(box.x, box.width)
export const endY = (box: Rectangle<LinearExpr>): LinearExpr => lAdd(box.y, box.height)

/** Rectangles may touch and empty rectangles have no extent to occlude or overlap. */
export const rectangleSeparation = (id: string, a: Rectangle<LinearExpr>, b: Rectangle<LinearExpr>): readonly LinearConstraint[] => [
  linearConstraint(`${id}_a_empty_w`, a.width, "<=", lConst(0)),
  linearConstraint(`${id}_a_empty_h`, a.height, "<=", lConst(0)),
  linearConstraint(`${id}_b_empty_w`, b.width, "<=", lConst(0)),
  linearConstraint(`${id}_b_empty_h`, b.height, "<=", lConst(0)),
  linearConstraint(`${id}_a_before_x`, endX(a), "<=", b.x),
  linearConstraint(`${id}_b_before_x`, endX(b), "<=", a.x),
  linearConstraint(`${id}_a_before_y`, endY(a), "<=", b.y),
  linearConstraint(`${id}_b_before_y`, endY(b), "<=", a.y),
]

export const validRectangle = (box: Rectangle<number>): boolean =>
  Number.isFinite(box.x) && Number.isFinite(box.y) && Number.isFinite(box.width) && Number.isFinite(box.height) && box.width >= 0 && box.height >= 0
