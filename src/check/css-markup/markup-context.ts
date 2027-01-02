// Markup context checks: css/orientation-lock (WCAG 1.3.4), css/container-no-ancestor, and css/sticky-clipped.
import type { ContainerCondition } from "lightningcss"
import type { CssCondition, StyleEntry } from "../../extract/css-rules/model"
import type { MarkupElement } from "../../extract/css-markup/model"
import { typedValue } from "../../lang/css/declaration"
import { cssText, isSymbol, topLevelIndex, trimCss, type CssToken } from "../../lang/css/tokens"
import { comparePriority } from "../css/cascade"
import { both, Environment, mediaFeature, negate } from "../css/environment"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts } from "../css/solver"
import { describe, type Chain } from "./ancestry"
import { everywhere, never } from "./match"
import { StyleQuery, type StyleWorld } from "./style"

const isRootOrMainSelector = (entry: StyleEntry): boolean => {
  const parts = entry.selector.components
  return parts.some((c) => {
    if (c.type === "type" && ["html", "body", "main"].includes(c.name.toLowerCase())) return true
    if (c.type === "id" && ["root", "app", "main", "page", "viewport", "content"].includes(c.name.toLowerCase())) return true
    if (c.type === "class" && ["app", "page", "viewport", "main-content", "shell", "wrapper"].includes(c.name.toLowerCase())) return true
    if (c.type === "pseudo-class" && c.kind === "root") return true
    if (c.type === "attribute" && c.name.toLowerCase() === "role" && c.operation?.value === "main") return true
    return false
  })
}

const isRootOrMainElement = (element: MarkupElement): boolean => {
  const tag = element.tag.toLowerCase()
  if (tag === "html" || tag === "body" || tag === "main") return true
  if (element.attributes.get("role")?.toLowerCase() === "main") return true
  const id = element.attributes.get("id")?.toLowerCase()
  if (id !== undefined && ["root", "app", "main", "page", "viewport", "content"].includes(id)) return true
  return element.classes.parts.some(({ names }) => names.some((n) => ["app", "page", "viewport", "main-content", "shell"].includes(n.slice(n.lastIndexOf("#") + 1).toLowerCase())))
}

const isHidingDeclaration = (property: string, tokens: readonly CssToken[]): string | undefined => {
  const text = cssText(tokens).toLowerCase()
  if (property === "display" && text === "none") return "display: none"
  if (property === "visibility" && text === "hidden") return "visibility: hidden"
  if (property === "opacity") {
    const parsed = typedValue("opacity", text)
    if (typeof parsed === "number" && parsed === 0) return "opacity: 0"
  }
  return undefined
}

const angleDegrees = (angle: { readonly type: string; readonly value: number }): number => {
  switch (angle.type) {
    case "deg":
      return angle.value
    case "turn":
      return angle.value * 360
    case "grad":
      return angle.value * 0.9
    case "rad":
      return (angle.value * 180) / Math.PI
    default:
      return 0
  }
}

const isQuarterTurn = (deg: number): boolean => {
  const norm = ((deg % 360) + 360) % 360
  return Math.abs(norm - 90) < 1 || Math.abs(norm - 270) < 1
}

const isViewportRotation = (property: string, tokens: readonly CssToken[]): string | undefined => {
  const text = cssText(tokens)
  if (property === "rotate") {
    const parsed = typedValue("rotate", text) as { readonly type?: string; readonly angle?: { readonly type: string; readonly value: number } } | undefined
    if (parsed?.angle !== undefined && isQuarterTurn(angleDegrees(parsed.angle))) return `rotate: ${text}`
  }
  if (property === "transform") {
    const parsed = typedValue("transform", text) as readonly { readonly type?: string; readonly value?: { readonly type: string; readonly value: number } }[] | undefined
    if (parsed?.some((fn) => (fn.type === "rotate" || fn.type === "rotateZ") && fn.value !== undefined && isQuarterTurn(angleDegrees(fn.value)))) return `transform: ${text}`
  }
  return undefined
}

const orientationRestricted = async (
  conditions: readonly CssCondition[],
  solve: CssSolver | undefined
): Promise<"portrait" | "landscape" | "both" | { readonly unknown: string }> => {
  const portraitEnv = new Environment()
  const portraitCond = portraitEnv.condition(mediaFeature("orientation", "portrait")).yes
  const pResult = await decide(solve, portraitEnv, [portraitEnv.applies(conditions), portraitCond])
  if (pResult.status === "unknown") return { unknown: pResult.reason }
  const lEnv = new Environment()
  const landscapeCond = lEnv.condition(mediaFeature("orientation", "landscape")).yes
  const lResult = await decide(solve, lEnv, [lEnv.applies(conditions), landscapeCond])
  if (lResult.status === "unknown") return { unknown: lResult.reason }
  if (pResult.status === "sat" && lResult.status === "unsat") {
    const u = unsupportedText(portraitEnv)
    return u === undefined ? "portrait" : { unknown: `it depends on ${u}` }
  }
  if (lResult.status === "sat" && pResult.status === "unsat") {
    const u = unsupportedText(lEnv)
    return u === undefined ? "landscape" : { unknown: `it depends on ${u}` }
  }
  return "both"
}

/** Has a sibling/alternate rule that clearly exposes content only in the opposite orientation? */
const locksContent = (entry: StyleEntry, world: StyleWorld): boolean => {
  if (isRootOrMainSelector(entry)) return true
  const env = new Environment()
  const query = new StyleQuery(world, env, "any")
  return world.markup.elements.some((el) => {
    if (!isRootOrMainElement(el)) return false
    const chains = world.chains(el) ?? []
    return chains.some((chain) => query.matches(entry, (n) => n, chain, 0).no !== everywhere)
  })
}

/** css/orientation-lock (WCAG 1.3.4): media queries that hide or rotate main content in only one orientation. */
export const checkOrientationLock = async (world: StyleWorld, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const portrait = mediaFeature("orientation", "portrait")
  const landscape = mediaFeature("orientation", "landscape")
  for (const sheet of world.all()) {
    for (const entry of sheet.entries) {
      if (entry.conditions.length === 0) continue
      const reason = isHidingDeclaration(entry.declaration.property, entry.declaration.value) ?? isViewportRotation(entry.declaration.property, entry.declaration.value)
      if (reason === undefined) continue
      // Fast pre-check: only run Z3 orientation queries when conditions mention orientation or viewport geometry.
      const env = new Environment()
      const hasOrientation = await decide(solve, env, [
        entry.conditions.length === 0 ? "never" : env.applies(entry.conditions),
        negate(both([env.condition(portrait).yes, env.condition(landscape).yes])),
      ])
      if (hasOrientation.status === "unknown") {
        out.report({
          file: entry.declaration.file,
          line: entry.declaration.line,
          subject: entry.selector.text,
          severity: "inconclusive",
          message: `Cannot check orientation lock on '${entry.selector.text}': ${hasOrientation.reason}.`,
        })
        continue
      }
      const restricted = await orientationRestricted(entry.conditions, solve)
      if (typeof restricted === "object") {
        out.report({
          file: entry.declaration.file,
          line: entry.declaration.line,
          subject: entry.selector.text,
          severity: "inconclusive",
          message: `Cannot check orientation lock on '${entry.selector.text}': ${restricted.unknown}.`,
        })
        continue
      }
      if (restricted === "both") {
        out.pass(entry.declaration.file)
        continue
      }
      if (!locksContent(entry, world)) {
        out.pass(entry.declaration.file)
        continue
      }
      out.report({
        file: entry.declaration.file,
        line: entry.declaration.line,
        subject: entry.selector.text,
        severity: "error",
        message: `'${entry.selector.text}' applies '${reason}' only in ${restricted} orientation, locking content orientation (WCAG 1.3.4).`,
        witness: JSON.stringify({ selector: entry.selector.text, declaration: reason, orientation: restricted }),
      })
    }
  }
  return out
}

const containerNeeds = (condition: ContainerCondition | undefined): { readonly size: boolean; readonly block: boolean } => {
  if (condition === undefined) return { size: false, block: false }
  if (condition.type === "style") return { size: false, block: false }
  if (condition.type === "not") return containerNeeds(condition.value)
  if (condition.type === "operation") {
    const subs = condition.conditions.map(containerNeeds)
    return { size: subs.some((s) => s.size), block: subs.some((s) => s.block) }
  }
  if (condition.type === "feature") {
    const name = condition.value.name.toLowerCase()
    if (name === "height" || name === "block-size" || name === "aspect-ratio" || name === "orientation") return { size: true, block: true }
    if (name === "width" || name === "inline-size") return { size: true, block: false }
  }
  return { size: true, block: false }
}

const parseContainerShorthand = (tokens: readonly CssToken[]): { readonly names: readonly string[]; readonly type?: string } => {
  const slash = topLevelIndex(tokens, 0, (t) => isSymbol(t, "/"))
  const nameTokens = slash < 0 ? tokens : trimCss(tokens.slice(0, slash))
  const typeTokens = slash < 0 ? [] : trimCss(tokens.slice(slash + 1))
  const names = nameTokens.filter((t) => t.kind === "ident" && t.value.toLowerCase() !== "none").map((t) => t.value)
  const type = typeTokens[0]?.kind === "ident" ? typeTokens[0].value.toLowerCase() : undefined
  return { names, ...(type === undefined ? {} : { type }) }
}

const ancestorMatchesContainer = (query: StyleQuery, chain: Chain, at: number, needName: string | undefined, needBlock: boolean): "yes" | "no" | "open" => {
  const shortDecl = query.declared(chain, at, "container")
  const typeDecl = query.declared(chain, at, "container-type")
  const nameDecl = query.declared(chain, at, "container-name")
  if (shortDecl.open.length > 0 || typeDecl.open.length > 0 || (needName !== undefined && nameDecl.open.length > 0)) return "open"
  const orderOf = (c: { readonly entry?: StyleEntry }): StyleEntry | undefined => c.entry
  const winnerOf = (
    items: readonly { readonly entry?: StyleEntry; readonly tokens: readonly CssToken[] }[]
  ): { readonly entry?: StyleEntry; readonly tokens: readonly CssToken[] } | undefined => {
    const withEntry = items.filter((item) => item.entry !== undefined)
    if (withEntry.length === 0) return items[0]
    return withEntry.sort((a, b) => comparePriority(b.entry!, a.entry!))[0]
  }
  const winType = winnerOf([...shortDecl.cases, ...typeDecl.cases])
  const winName = winnerOf([...shortDecl.cases, ...nameDecl.cases])
  const types = new Set<string>()
  const names = new Set<string>()
  if (winType !== undefined) {
    if (winType.entry?.declaration.property === "container" || shortDecl.cases.includes(winType as never)) {
      const parsed = parseContainerShorthand(winType.tokens)
      if (parsed.type !== undefined) types.add(parsed.type)
    } else {
      const word = winType.tokens.length === 1 && winType.tokens[0]?.kind === "ident" ? winType.tokens[0].value.toLowerCase() : undefined
      if (word !== undefined) types.add(word)
    }
  }
  if (winName !== undefined) {
    if (orderOf(winName)?.declaration.property === "container" || shortDecl.cases.includes(winName as never)) {
      for (const n of parseContainerShorthand(winName.tokens).names) names.add(n)
    } else {
      for (const t of winName.tokens) if (t.kind === "ident" && t.value.toLowerCase() !== "none") names.add(t.value)
    }
  }
  // When both a shorthand and a longhand exist with equal order (e.g. inline style), union known names/types conservatively.
  if (winType !== undefined && winName !== undefined && shortDecl.cases.length > 0) {
    for (const c of shortDecl.cases) {
      const parsed = parseContainerShorthand(c.tokens)
      if (winType.entry === undefined && parsed.type !== undefined) types.add(parsed.type)
      if (winName.entry === undefined) for (const n of parsed.names) names.add(n)
    }
  }
  const typeOk = types.has("size") || (!needBlock && types.has("inline-size"))
  if (!typeOk) return "no"
  if (needName !== undefined && !names.has(needName)) return "no"
  return "yes"
}

/** css/container-no-ancestor: `@container` rules whose matched elements lack a qualifying container ancestor. */
export const checkContainerNoAncestor = (world: StyleWorld): CssVerdicts => {
  const out = new Verdicts()
  for (const sheet of world.all()) {
    const reported = new Set<string>()
    for (const entry of sheet.entries) {
      const containerConds = entry.conditions.filter((c): c is Extract<CssCondition, { kind: "container" }> => c.kind === "container")
      if (containerConds.length === 0) continue
      const key = `${entry.rule.file}:${entry.rule.line}:${entry.selector.text}`
      if (reported.has(key)) continue
      reported.add(key)
      for (const cond of containerConds) {
        const needs = containerNeeds(cond.condition)
        if (!needs.size) continue
        const env = new Environment()
        const query = new StyleQuery(world, env, "any")
        const className = (name: string): string => (sheet.entry.match(/\.module\.(?:css|scss|sass)$/i) ? `${sheet.entry}#${name}` : name)
        for (const element of world.markup.elements) {
          if (element.kind !== "host") continue
          const chains = world.chains(element)
          const site = { file: entry.rule.file, line: entry.rule.line, subject: `${cond.text} -> ${describe(element)}` }
          if (chains === undefined) {
            out.report({ ...site, severity: "inconclusive", message: `Cannot verify container ancestor for ${describe(element)}: too many ancestor chains.` })
            continue
          }
          let matched = false
          let hasOpen = false
          let hasMissing = false
          for (const chain of chains) {
            if (query.matches(entry, className, chain, 0).no === everywhere) continue
            matched = true
            let satisfied = false
            let chainOpen = false
            for (let i = 1; i < chain.length; i += 1) {
              if (chain[i] === "open") {
                chainOpen = true
                continue
              }
              const res = ancestorMatchesContainer(query, chain, i, cond.name, needs.block)
              if (res === "yes") {
                satisfied = true
                break
              }
              if (res === "open") chainOpen = true
            }
            if (!satisfied) {
              if (chainOpen) hasOpen = true
              else hasMissing = true
            }
          }
          if (!matched) continue
          if (hasMissing) {
            out.report({
              ...site,
              severity: "error",
              message: `Rule '${entry.selector.text}' inside '${cond.text}' matches ${describe(element)} with no ancestor declaring a matching container-type${cond.name ? ` and container-name '${cond.name}'` : ""}.`,
              witness: JSON.stringify({ selector: entry.selector.text, query: cond.text, element: describe(element) }),
            })
          } else if (hasOpen) {
            out.report({
              ...site,
              severity: "inconclusive",
              message: `Cannot verify a container ancestor for ${describe(element)} under '${cond.text}' because its ancestry is open.`,
            })
          } else {
            out.pass(entry.rule.file)
          }
        }
      }
    }
  }
  return out
}

const hardClip = new Set(["hidden", "clip"])
const scrollContainer = new Set(["auto", "scroll"])

/** css/sticky-clipped: `position: sticky` inside an ancestor with `overflow` in `hidden|clip|scroll|auto`. */
export const checkStickyClipped = (world: StyleWorld): CssVerdicts => {
  const out = new Verdicts()
  for (const element of world.markup.elements) {
    if (element.kind !== "host") continue
    const chains = world.chains(element)
    const site = { file: element.file, line: element.line, subject: describe(element) }
    if (chains === undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot check sticky clipping on ${describe(element)}: too many ancestor chains.` })
      continue
    }
    let reported = false
    for (const chain of chains) {
      const env = new Environment()
      const query = new StyleQuery(world, env, "rest")
      const pos = query.value(chain, 0, "position")
      const isSticky = pos.cases.some((c) => c.tokens.length === 1 && c.tokens[0]?.kind === "ident" && c.tokens[0].value.toLowerCase() === "sticky")
      if (!isSticky) continue
      let hitHard: { readonly ancestor: MarkupElement; readonly prop: string; readonly value: string } | undefined
      let hitScroll: { readonly ancestor: MarkupElement; readonly prop: string; readonly value: string } | undefined
      let chainOpen = false
      let openReason: string | undefined
      for (let i = 1; i < chain.length; i += 1) {
        const ancestor = chain[i]!
        if (ancestor === "open") {
          chainOpen = true
          openReason ??= "an ancestor is outside the project"
          continue
        }
        if (ancestor.tag.toLowerCase() === "html") continue
        for (const prop of ["overflow-x", "overflow-y"] as const) {
          const ov = query.value(chain, i, prop)
          if (ov.open.length > 0) {
            chainOpen = true
            openReason ??= ov.open[0]!.reason
          }
          for (const c of ov.cases) {
            const word = c.tokens.length === 1 && c.tokens[0]?.kind === "ident" ? c.tokens[0].value.toLowerCase() : undefined
            if (word === undefined) continue
            if (hardClip.has(word) && c.when !== never) hitHard ??= { ancestor, prop, value: word }
            else if (scrollContainer.has(word) && c.when !== never) hitScroll ??= { ancestor, prop, value: word }
          }
        }
      }
      if (hitHard !== undefined) {
        const note =
          hitHard.value === "hidden" ? "creates a non-scrollable container that traps sticky positioning" : "clips the sticky element at the ancestor boundary (CSS Overflow 3)"
        out.report({
          ...site,
          severity: "error",
          message: `Sticky element ${describe(element)} has ancestor ${describe(hitHard.ancestor)} with '${hitHard.prop}: ${hitHard.value}', which ${note}.`,
          witness: JSON.stringify({ sticky: describe(element), ancestor: describe(hitHard.ancestor), property: hitHard.prop, value: hitHard.value }),
        })
        reported = true
        break
      }
      if (hitScroll !== undefined) {
        out.report({
          ...site,
          severity: "warning",
          message: `Sticky element ${describe(element)} has ancestor ${describe(hitScroll.ancestor)} with '${hitScroll.prop}: ${hitScroll.value}', which establishes an inner scroll container and prevents sticking to the outer viewport.`,
          witness: JSON.stringify({ sticky: describe(element), ancestor: describe(hitScroll.ancestor), property: hitScroll.prop, value: hitScroll.value }),
        })
        reported = true
        break
      }
      if (chainOpen) {
        out.report({
          ...site,
          severity: "inconclusive",
          message: `Cannot verify whether sticky element ${describe(element)} is clipped: ${openReason ?? "its ancestry is open"}.`,
        })
        reported = true
        break
      }
      out.pass(element.file)
    }
    if (!reported && chains.length === 0) out.pass(element.file)
  }
  return out
}
