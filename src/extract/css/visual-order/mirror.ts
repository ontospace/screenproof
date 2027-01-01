import { lVar, linearConstraint, type LinearObligation } from "../../../check/layout/constraints"
import type { DocumentElement } from "../document"
import type { Rect } from "../reflow/box-model"
import { minus, plus, zero } from "../reflow/geometry"
import { edgeX, edgeY, mappedRect, type Worlds } from "./decision"
import type { Trace } from "./trace"

export interface LayoutSubject {
  readonly key: string
  readonly node: DocumentElement
  readonly kind: "box" | "text"
  readonly rect: Rect
}

/** A visual text line is one extent. Letter and word positions inside a bidi
 * run need not be reflected when its paragraph's base direction changes. */
export const subjects = (trace: Trace): readonly LayoutSubject[] => {
  const placements = (trace.scene?.boxes ?? []).map((box) => ({ key: `box_${box.node.order}`, node: box.node, kind: "box" as const, rect: box.outer }))
  const lines = new Map<string, { node: DocumentElement; rect: Rect }>()
  for (const part of trace.scene?.text ?? []) {
    if (!trace.styles.text(part.node).visibility || part.value.trim() === "") continue
    const key = `text_${part.box.node.order}_${part.line}`
    const current = lines.get(key)
    if (current === undefined) lines.set(key, { node: part.box.node, rect: part.rect })
    else {
      const g = trace.geometry
      const x = g.min(current.rect.x, part.rect.x)
      const y = g.min(current.rect.y, part.rect.y)
      const right = g.max(edgeX(current.rect), edgeX(part.rect))
      const bottom = g.max(edgeY(current.rect), edgeY(part.rect))
      current.rect = { x, y, width: minus(right, x), height: minus(bottom, y) }
    }
  }
  return [...placements, ...[...lines].map(([key, line]) => ({ key, ...line, kind: "text" as const }))]
}

interface SubjectModel {
  readonly site: DocumentElement
  readonly id: string
  readonly kind: LayoutSubject["kind"]
  readonly first?: Rect
  readonly second?: Rect
  readonly comparison: "mirror" | "fixed-direction-island"
  readonly obligations: readonly LinearObligation[]
}

const islandFor = (node: DocumentElement, includeSelf: boolean): DocumentElement | undefined => {
  for (let current = includeSelf ? node : node.parent; current?.parent !== undefined; current = current.parent) {
    const dir = current.attributes.get("dir")?.toLowerCase()
    if (dir === "ltr" || dir === "rtl") return current
  }
  return undefined
}

export const mirrorObligations = (left: Trace, right: Trace, worlds: Worlds, first: readonly LayoutSubject[], second: readonly LayoutSubject[]): readonly SubjectModel[] => {
  const a = new Map(first.map((item) => [item.key, item]))
  const b = new Map(second.map((item) => [item.key, item]))
  const out: SubjectModel[] = []
  for (const key of new Set([...a.keys(), ...b.keys()])) {
    const first = a.get(key)
    const second = b.get(key)
    const node = first?.node ?? second!.node
    if (node === left.document.root || node === right.document.root) continue
    const kind = first?.kind ?? second!.kind
    const leftRect = first === undefined ? undefined : mappedRect(first.rect, worlds.first)
    const rightRect = second === undefined ? undefined : mappedRect(second.rect, worlds.second)
    const leftIsland = first === undefined ? undefined : islandFor(first.node, kind === "text")
    const rightIsland = second === undefined ? undefined : islandFor(second.node, kind === "text")
    const leftOwner = leftIsland === undefined ? undefined : left.boxes.get(leftIsland)
    const rightOwner = rightIsland === undefined ? undefined : right.boxes.get(rightIsland)
    const fixed = leftOwner !== undefined && rightOwner !== undefined && leftOwner.style.direction === rightOwner.style.direction
    const comparison = fixed ? "fixed-direction-island" : "mirror"
    const make = (name: string, a: Rect[keyof Rect], b: Rect[keyof Rect]): LinearObligation => ({ kind: "atom", constraint: linearConstraint(`${key}_${name}`, a, "=", b) })
    if (leftRect === undefined || rightRect === undefined) {
      const exists = leftRect ?? rightRect!
      out.push({
        site: node,
        id: key,
        kind,
        ...(leftRect === undefined ? {} : { first: leftRect }),
        ...(rightRect === undefined ? {} : { second: rightRect }),
        comparison,
        obligations: [
          {
            kind: "or",
            id: `${key}_absence`,
            clauses: [linearConstraint(`${key}_empty_width`, exists.width, "=", zero), linearConstraint(`${key}_empty_height`, exists.height, "=", zero)],
          },
        ],
      })
    } else {
      const inline = fixed
        ? make("internal_inline_origin", minus(leftRect.x, worlds.first(leftOwner.outer.x)), minus(rightRect.x, worlds.second(rightOwner.outer.x)))
        : make("inline_mirror", plus(edgeX(leftRect), rightRect.x), lVar("vw"))
      out.push({
        site: node,
        id: key,
        kind,
        first: leftRect,
        second: rightRect,
        comparison,
        obligations: [inline, make("width", leftRect.width, rightRect.width), make("block_origin", leftRect.y, rightRect.y), make("height", leftRect.height, rightRect.height)],
      })
    }
  }
  return out
}
