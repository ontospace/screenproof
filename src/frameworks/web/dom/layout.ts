import { cssWords, isIdent, isSymbol, splitCss, type CssToken } from "../../../extract/css/syntax"
import { invalid, valueOf, type Reading } from "../../../extract/css/cascade"
import { addRat, compareRat, decimalRational, divRat, mulRat, ZERO, type Rational } from "../../../check/layout/rational"
import { describeMedia } from "../../../extract/css/media"
import { FIXED, type DomNode, type DomSnapshot, Unsupported, inclusiveParents, label, relation, seq, type Projection, type Incomplete } from "./model"
import { displayOf, type DomStyles } from "./styles"
import { createsFixedBlock, transformProperties, filterProperties } from "./fixed-values"

const containingProperties = [...transformProperties, ...filterProperties, "contain", "will-change", "content-visibility", "container-type"] as const
const transformableDisplay = (display: string): boolean => !["inline", "table-column", "table-column-group"].includes(display)
const childrenBlock = (display: string): boolean => display !== "none" && display !== "contents"

const containKeywords = (tokens: readonly CssToken[]): Reading<boolean> => {
  const words = cssWords(tokens)
  if (!words.every((word) => word.length === 1 && word[0]?.kind === "ident")) return invalid
  const keys = words.map((word) => word[0]!.value.toLowerCase())
  if (keys.length === 1 && ["none", "strict", "content"].includes(keys[0]!)) return valueOf(keys[0] !== "none")
  if (
    keys.some((key) => !["size", "inline-size", "layout", "paint", "style"].includes(key)) ||
    new Set(keys).size !== keys.length ||
    (keys.includes("size") && keys.includes("inline-size"))
  )
    return invalid
  return valueOf(keys.includes("layout") || keys.includes("paint"))
}

const willChange = (tokens: readonly CssToken[]): Reading<ReadonlySet<string>> => {
  const terms = splitCss(tokens, (token) => isSymbol(token, ","))
  if (terms.length === 1 && isIdent(terms[0]![0], "auto") && terms[0]!.length === 1) return valueOf(new Set())
  if (!terms.every((term) => term.length === 1 && term[0]?.kind === "ident" && !["auto", "none", "all", "will-change"].includes(term[0].value.toLowerCase()))) return invalid
  return valueOf(new Set(terms.map((term) => term[0]!.value.toLowerCase())))
}

const word =
  (values: readonly string[]) =>
  (tokens: readonly CssToken[]): Reading<string> => {
    if (tokens.length !== 1 || tokens[0]?.kind !== "ident") return invalid
    const key = tokens[0].value.toLowerCase()
    return values.includes(key) ? valueOf(key) : invalid
  }

export interface AncestorBox {
  readonly node: DomNode
  readonly box: boolean
  readonly transformable: boolean
  readonly transform: boolean
  readonly filter: boolean
  readonly perspective: boolean
  readonly contain: boolean
  readonly transformHint: boolean
  readonly filterHint: boolean
  readonly root: boolean
  readonly top: boolean
}

export const position = (styles: DomStyles, state: DomSnapshot, node: DomNode): string =>
  styles.slot(state, node, "position", "static", word(["static", "relative", "absolute", "fixed", "sticky"]))

const containment = (styles: DomStyles, state: DomSnapshot, node: DomNode, animation = new Set<string>()): AncestorBox => {
  const display = displayOf(styles, state, node)
  const read = (property: string): boolean => styles.slot(state, node, property, false, (tokens) => createsFixedBlock(property, tokens))
  const transform = transformProperties.slice(0, 4).some(read)
  const perspective = read("perspective")
  const filter = filterProperties.some(read)
  const will = styles.slot(state, node, "will-change", new Set<string>(), willChange)
  const explicitContain = styles.slot(state, node, "contain", false, containKeywords)
  const contentVisibility = styles.slot(state, node, "content-visibility", "visible", word(["visible", "auto", "hidden"]))
  const container = styles.slot(state, node, "container-type", "normal", word(["normal", "size", "inline-size", "scroll-state"]))
  const containsBox = explicitContain || contentVisibility !== "visible" || will.has("contain") || animation.has("contain")
  // CSS containment doesn't establish formatting or containing blocks on
  // non-atomic inline boxes and internal table boxes other than table cells.
  const eligibleContainment = display !== "inline" && (display === "table-cell" || !display.startsWith("table-"))
  if (container !== "normal" && container !== "scroll-state") {
    throw new Unsupported(node.site, "Container query containment needs a browser profile for fixed containing blocks.")
  }
  return {
    node,
    box: childrenBlock(display),
    transformable: transformableDisplay(display),
    transform,
    perspective,
    filter,
    contain: containsBox && eligibleContainment,
    transformHint: transformProperties.some((property) => will.has(property) || animation.has(property)),
    filterHint: filterProperties.some((property) => will.has(property) || animation.has(property)),
    root: node.tag === "html" && state.tree.get(node) === state.root,
    top: state.top.includes(node),
  }
}

const dafnyBox = ({ node, box, transformable, transform, filter, perspective, contain, transformHint, filterHint, root, top }: AncestorBox) =>
  relation("FixedBox", node.id, box, transformable, transform, filter, perspective, contain, transformHint, filterHint, root, top)

const owner = (subjectTop: boolean, ancestors: readonly AncestorBox[]): DomNode | undefined => {
  if (subjectTop) return undefined
  for (const box of ancestors) {
    if (box.box && (box.contain || (box.transformable && (box.transform || box.perspective || box.transformHint)) || (!box.root && (box.filter || box.filterHint)))) return box.node
    if (box.top) break
  }
  return undefined
}

export const viewportFixed = (styles: DomStyles, state: DomSnapshot, node: DomNode): boolean =>
  position(styles, state, node) === "fixed" &&
  owner(
    state.top.includes(node),
    ancestry(state, node).map((parent) => containment(styles, state, parent))
  ) === undefined

const compare = (
  styles: DomStyles,
  before: DomSnapshot,
  after: DomSnapshot,
  node: DomNode,
  change: string,
  animationBefore = new Map<DomNode, Set<string>>(),
  animationAfter = new Map<DomNode, Set<string>>()
): Projection | undefined => {
  if (position(styles, before, node) !== "fixed" || position(styles, after, node) !== "fixed") return undefined
  if (displayOf(styles, before, node) === "none" || displayOf(styles, after, node) === "none") return undefined
  const beforeAncestors = ancestry(before, node)
  const afterAncestors = ancestry(after, node)
  if (
    before.top.includes(node) !== after.top.includes(node) ||
    beforeAncestors.length !== afterAncestors.length ||
    beforeAncestors.some((parent, at) => parent !== afterAncestors[at] || before.top.includes(parent) !== after.top.includes(parent))
  )
    return undefined
  if (beforeAncestors.some((parent) => displayOf(styles, before, parent) === "none") || afterAncestors.some((parent) => displayOf(styles, after, parent) === "none"))
    return undefined
  const lower = (snapshot: DomSnapshot, parents: readonly DomNode[], animation: ReadonlyMap<DomNode, Set<string>>): AncestorBox[] =>
    parents.map((ancestor) => containment(styles, snapshot, ancestor, animation.get(ancestor)))
  const first = lower(before, beforeAncestors, animationBefore)
  const second = lower(after, afterAncestors, animationAfter)
  const top = [before.top.includes(node), after.top.includes(node)] as const
  const initialOwner = owner(top[0], first)
  const finalOwner = owner(top[1], second)
  const selector = candidateSelector(node, after)
  return {
    ...node.site,
    rule: FIXED,
    proposition: relation("StableFixedOwner", true, true, ...top, seq(first.map(dafnyBox)), seq(second.map(dafnyBox))),
    property: "A fixed box keeps the same containing block across the modeled style change.",
    violation: "A style change moves a fixed box into or out of an ancestor containing block.",
    witness: {
      element: label(node),
      change,
      environment: describeMedia(after.environment),
      from: initialOwner === undefined ? "viewport" : label(initialOwner),
      to: finalOwner === undefined ? "viewport" : label(finalOwner),
      before: first.map((item) => ({ ...item, node: label(item.node) })),
      after: second.map((item) => ({ ...item, node: label(item.node) })),
      ...(selector === undefined
        ? {}
        : {
            cegarWitness: {
              kind: "css-fixed-trap",
              selector,
              viewport: { width: viewport(after.environment.width), height: viewport(after.environment.height), fontScale: 1 },
              ...(after.hover === undefined ? {} : { hover: candidateSelector(after.hover, after) }),
            },
          }),
    },
  }
}

const viewport = ({ lo, hi }: { readonly lo: number; readonly hi: number }): number => (lo === hi ? lo : hi === Infinity ? Math.max(1, lo + 1) : (lo + hi) / 2)

const candidateSelector = (node: DomNode, state: DomSnapshot): string | undefined => {
  const subject = state.tree.get(node)
  if (subject === undefined) return undefined
  const id = subject.attributes.get("id")
  if (id !== undefined && /^[A-Za-z][A-Za-z0-9_-]*$/.test(id) && state.connected.filter((item) => state.tree.get(item)?.attributes.get("id") === id).length === 1) return "#" + id
  const path: string[] = []
  for (let current: typeof subject | undefined = subject; current !== undefined && current !== state.root; current = current.parent) {
    if (current.tag === "#shadow-root" || current.parent === undefined) return undefined
    path.unshift(`${current.tag}:nth-child(${current.parent.children.indexOf(current) + 1})`)
  }
  return ["html", ...path].join(" > ")
}

const ancestry = (state: DomSnapshot, node: DomNode): DomNode[] => {
  const path: DomNode[] = []
  for (let current = state.tree.get(node)?.parent; current !== undefined; current = current.parent) {
    const original = state.nodes.get(current)
    if (original?.kind === "element") path.push(original)
    if (current.tag === "#shadow-root") {
      if (original?.host !== undefined)
        path.push(
          original.host,
          ...inclusiveParents(original.host)
            .slice(1)
            .filter((parent) => parent.kind === "element")
        )
      break
    }
  }
  return path
}

interface AnimationSpan {
  readonly node: DomNode
  readonly end: Rational | undefined
  readonly flags: Set<string>
}

const spans = (styles: DomStyles, state: DomSnapshot, nodes: readonly DomNode[]): AnimationSpan[] => {
  const out: AnimationSpan[] = []
  for (const node of nodes) {
    for (const anim of styles.animations(state, node)) {
      if (anim.name === null || anim.timeline === "none") continue
      const value = styles.values(state, node)
      // The same cascade decides which keyframes rule is active under these
      // media conditions. Keyframe declarations are animation-origin effects.
      const keyframes = styles.keyframes(state, node, anim.name)
      if (keyframes.kind === "unknown") throw new Unsupported(node.site, keyframes.reason)
      if (keyframes.kind !== "value") continue
      if (keyframes.value.syntaxIssue !== undefined) throw new Unsupported(node.site, keyframes.value.syntaxIssue)
      const flags = new Set<string>()
      for (const frame of keyframes.value.frames)
        for (const decl of frame.declarations) {
          if (decl.important || !containingProperties.some((property) => property === decl.property)) continue
          // The pinned containment and will-change grammars classify these
          // properties as non-animatable. Synchronous style updates still apply.
          if (decl.property === "contain" || decl.property === "will-change") continue
          if (decl.property === "content-visibility" || decl.property === "container-type")
            throw new Unsupported(node.site, `Discrete animated '${decl.property}' needs per-keyframe computed values.`)
          const spec = value.specified(decl.value)
          if (spec.kind === "unknown") throw new Unsupported(node.site, spec.reason)
          if (spec.kind !== "value") continue
          const valid = createsFixedBlock(decl.property, spec.value)
          if (valid.kind === "unknown") throw new Unsupported(node.site, valid.reason)
          if (valid.kind === "value") flags.add(decl.property)
        }
      const end =
        anim.play === "paused" || anim.iteration === "infinite" || anim.fill === "both" || anim.fill === "forwards"
          ? undefined
          : addRat(decimalRational(anim.delay), mulRat(decimalRational(anim.duration), decimalRational(anim.iteration)))
      if (end === undefined || compareRat(end, ZERO) > 0) out.push({ node, end, flags })
    }
  }
  return out
}

const activeHints = (items: readonly AnimationSpan[], time: Rational): Map<DomNode, Set<string>> => {
  const state = new Map<DomNode, Set<string>>()
  for (const item of items) {
    if (item.end !== undefined && compareRat(time, item.end) >= 0) continue
    const flags = state.get(item.node) ?? new Set<string>()
    state.set(item.node, flags)
    for (const flag of item.flags) flags.add(flag)
  }
  return state
}

export const inspectFixed = (styles: DomStyles, snapshots: readonly DomSnapshot[], hovered: readonly DomSnapshot[], rows: Projection[], issues: Incomplete[]): void => {
  const last = snapshots.at(-1)
  if (last === undefined) return
  // Only states with the same source DOM identity can witness a changed owner.
  // Each matched hover target activates :hover on its ancestor chain.
  const candidates = new Set(snapshots.flatMap((state) => state.connected))
  for (const element of candidates) {
    try {
      const mounted = snapshots.filter((state) => state.connected.includes(element))
      if (!mounted.some((state) => position(styles, state, element) === "fixed")) continue
      const emit = (row: Projection | undefined): void => {
        if (row !== undefined) rows.push(row)
      }
      const hint = new Map<DomSnapshot, AnimationSpan[]>()
      const model = (state: DomSnapshot): AnimationSpan[] => {
        const prior = hint.get(state)
        if (prior !== undefined) return prior
        const next = spans(styles, state, ancestry(state, element))
        hint.set(state, next)
        return next
      }
      for (let i = 1; i < snapshots.length; i += 1) {
        const first = snapshots[i - 1]!
        const second = snapshots[i]!
        if (first.connected.includes(element) && second.connected.includes(element))
          emit(compare(styles, first, second, element, "DOM style update", activeHints(model(first), ZERO), activeHints(model(second), ZERO)))
      }
      if (last.connected.includes(element))
        for (const state of hovered) emit(compare(styles, last, state, element, `hover ${label(state.hover!)}`, activeHints(model(last), ZERO), activeHints(model(state), ZERO)))
      for (const state of [...mounted, ...hovered.filter((state) => state.connected.includes(element))]) {
        const items = model(state)
        const ends = new Map(items.flatMap((item) => (item.end === undefined ? [] : [[item.end.join("/"), item.end] as const])))
        let previous = ZERO
        for (const end of [...ends.values()].sort(compareRat)) {
          const active = activeHints(items, divRat(addRat(previous, end), [2n, 1n]))
          const name = end[1] === 1n ? String(end[0]) : end.join("/")
          emit(compare(styles, state, state, element, `animation end at ${name}ms`, active, activeHints(items, end)))
          previous = end
        }
      }
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error
      issues.push({ ...error.site, rule: FIXED, reason: error.message })
    }
  }
}
