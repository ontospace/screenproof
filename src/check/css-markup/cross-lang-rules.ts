// Cross-language CSS + Markup + JS/TS checks.
import { lexer } from "css-tree"
import { namesClass, type ScriptFacts } from "../../extract/css-markup/script"
import { animationSlot } from "../../extract/css/animation-values"
import { readTransitions } from "../../extract/css/transitions"
import { variableUses, type CssSheet, type StyleEntry } from "../../extract/css-rules/model"
import { typedValue } from "../../lang/css/declaration"
import { parseSelectors } from "../../lang/css/selector"
import { isSymbol, type CssToken } from "../../lang/css/tokens"
import type { SelectorComponent } from "lightningcss"
import { Environment } from "../css/environment"
import { covers } from "../css/selectors"
import { Verdicts, type CssVerdicts } from "../css/solver"
import { describe } from "./ancestry"
import { everywhere } from "./match"
import { classNameIn, isModuleFile, StyleQuery, type StyleWorld } from "./style"

export interface CrossLangOptions {
  readonly tailwindActive: boolean
  readonly hasUnparsedStyles: boolean
}

const classNamesIn = (components: readonly SelectorComponent[]): readonly string[] => {
  const out: string[] = []
  for (const c of components) {
    if (c.type === "class") out.push(c.name)
    else if (c.type === "pseudo-class" && "selectors" in c && Array.isArray(c.selectors))
      for (const sub of c.selectors as readonly (readonly SelectorComponent[] | SelectorComponent)[])
        out.push(...classNamesIn(Array.isArray(sub) ? sub : [sub as SelectorComponent]))
  }
  return out
}

const collectDefinedClasses = (world: StyleWorld): ReadonlySet<string> => {
  const defined = new Set<string>()
  for (const sheet of world.all()) {
    const normalize = classNameIn(sheet)
    for (const { rule } of sheet.rules)
      for (const selector of rule.selector)
        for (const name of classNamesIn(selector.components)) {
          defined.add(normalize(name))
          // Plain class lookup also works when non-module stylesheets define the name.
          if (!isModuleFile(sheet.entry)) defined.add(name)
        }
  }
  return defined
}

/** css/undefined-class: classes referenced in markup that no loaded stylesheet defines. */
export const checkUndefinedClass = (world: StyleWorld, _facts: ScriptFacts, options: CrossLangOptions): CssVerdicts => {
  const out = new Verdicts()
  const defined = collectDefinedClasses(world)
  const moduleSheets = new Map<string, CssSheet>()
  for (const sheet of world.all()) if (isModuleFile(sheet.entry)) moduleSheets.set(sheet.entry, sheet)
  for (const element of world.markup.elements) {
    if (element.kind !== "host") continue
    const site = { file: element.file, line: element.line, subject: describe(element) }
    if (element.classes.open !== undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot check all classes on ${describe(element)}: ${element.classes.open}.` })
    }
    const used = [...new Set(element.classes.parts.flatMap(({ names }) => names))]
    for (const raw of used) {
      const hash = raw.lastIndexOf("#")
      // CSS module references are checked by css/module-missing-export, except when the module sheet is loaded.
      if (hash >= 0) {
        const modPath = raw.slice(0, hash)
        const exportName = raw.slice(hash + 1)
        const sheet = moduleSheets.get(modPath)
        if (sheet === undefined) continue
        if (sheet.issues.length > 0) {
          out.report({ ...site, severity: "inconclusive", message: `Cannot verify class '${exportName}' from '${modPath}' because the stylesheet has parse issues.` })
          continue
        }
        if (defined.has(raw)) out.pass(element.file)
        continue
      }
      if (defined.has(raw)) {
        out.pass(element.file)
        continue
      }
      if (options.tailwindActive) {
        out.report({ ...site, severity: "inconclusive", message: `Class '${raw}' on ${describe(element)} is not in the compiled CSS, and Tailwind CSS is active.` })
        continue
      }
      if (options.hasUnparsedStyles || !world.css.closed) {
        out.report({
          ...site,
          severity: "inconclusive",
          message: `Class '${raw}' on ${describe(element)} is not defined in the loaded stylesheets, and some styles are unavailable or failed to parse.`,
        })
        continue
      }
      out.report({
        ...site,
        severity: "error",
        message: `Class '${raw}' is used on ${describe(element)} but is not defined in any loaded stylesheet.`,
        witness: JSON.stringify({ class: raw, element: describe(element) }),
      })
    }
  }
  return out
}

const stripTrailingPseudoElement = (components: readonly SelectorComponent[]): readonly SelectorComponent[] => {
  const index = components.findIndex((c) => c.type === "pseudo-element")
  return index < 0 ? components : components.slice(0, index)
}

const isUniversalOrRoot = (components: readonly SelectorComponent[]): boolean =>
  components.length === 0 ||
  components.every(
    (c) => c.type === "universal" || (c.type === "pseudo-class" && c.kind === "root") || (c.type === "type" && (c.name.toLowerCase() === "html" || c.name.toLowerCase() === "body"))
  )

/** css/unused-selector: stylesheet selectors that match zero markup elements and are not referenced by scripts. */
export const checkUnusedSelector = (world: StyleWorld, facts: ScriptFacts, options: CrossLangOptions): CssVerdicts => {
  const out = new Verdicts()
  const env = new Environment()
  const query = new StyleQuery(world, env, "any")
  const hasMarkupOpen = world.markup.open.length > 0
  for (const sheet of world.all()) {
    const className = classNameIn(sheet)
    const seen = new Set<string>()
    for (const { rule } of sheet.rules) {
      for (const selector of rule.selector) {
        const key = `${rule.file}:${rule.line}:${selector.text}`
        if (seen.has(key)) continue
        seen.add(key)
        const base = stripTrailingPseudoElement(selector.components)
        if (isUniversalOrRoot(base)) continue
        const classes = classNamesIn(base)
        if (classes.some((name) => facts.classes.has(name) || facts.classes.has(className(name)) || namesClass(facts, name))) {
          out.pass(rule.file)
          continue
        }
        const entry: StyleEntry = {
          rule,
          conditions: [],
          selector: { ...selector, components: base },
          declaration: rule.declarations[0] ?? { file: rule.file, line: rule.line, property: "", value: [], important: false, order: 0 },
        }
        let matched = false
        let undetermined = false
        for (const element of world.markup.elements) {
          if (element.kind !== "host") continue
          const chains = world.chains(element)
          if (chains === undefined) {
            undetermined = true
            continue
          }
          for (const chain of chains) {
            const truth = query.matches(entry, className, chain, 0)
            if (truth.no !== everywhere) {
              matched = true
              break
            }
          }
          if (matched) break
        }
        if (matched) {
          out.pass(rule.file)
          continue
        }
        const site = { file: rule.file, line: rule.line, subject: selector.text }
        if (options.hasUnparsedStyles || !world.css.closed) {
          out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether selector '${selector.text}' is unused because some stylesheets are incomplete.` })
          continue
        }
        if (undetermined || hasMarkupOpen) {
          out.report({ ...site, severity: "inconclusive", message: `Cannot prove selector '${selector.text}' is unused because some markup or classes are dynamic.` })
          continue
        }
        out.report({
          ...site,
          severity: "warning",
          message: `Selector '${selector.text}' matches no element in the project markup and is not named by scripts.`,
          witness: JSON.stringify({ selector: selector.text }),
        })
      }
    }
  }
  return out
}

const moduleExportsOf = (sheet: CssSheet): ReadonlySet<string> => {
  const exports = new Set<string>()
  for (const { rule } of sheet.rules) for (const selector of rule.selector) for (const name of classNamesIn(selector.components)) exports.add(name)
  return exports
}

/** css/module-missing-export: CSS module member access for a class not exported by the compiled module. */
export const checkModuleMissingExport = (world: StyleWorld, facts: ScriptFacts): CssVerdicts => {
  const out = new Verdicts()
  const sheets = world.all()
  const findSheet = (mod: string): CssSheet | undefined => sheets.find((s) => s.entry === mod || s.files.includes(mod))
  for (const use of facts.modules) {
    const site = { file: use.file, line: use.line, subject: use.module }
    const sheet = findSheet(use.module)
    if (sheet === undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot verify CSS module '${use.module}' because it is not loaded in the project snapshot.` })
      continue
    }
    if (sheet.issues.length > 0) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot verify exports of CSS module '${use.module}' because it has parse issues.` })
      continue
    }
    if (use.names === undefined) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot verify dynamic key access on CSS module '${use.module}'.` })
      continue
    }
    const exports = moduleExportsOf(sheet)
    for (const name of use.names) {
      if (exports.has(name)) out.pass(use.file)
      else
        out.report({
          ...site,
          subject: `${use.module}#${name}`,
          severity: "error",
          message: `CSS module '${use.module}' does not export '${name}'.`,
          witness: JSON.stringify({ module: use.module, export: name, available: [...exports].sort() }),
        })
    }
  }
  return out
}

const matchPropertySyntax = (syntax: string, text: string): "match" | "mismatch" | "unknown" => {
  try {
    if (lexer.match(syntax, text).error === null) return "match"
  } catch {
    return "unknown"
  }
  if (syntax.trim() === "<color>" && typedValue("color", text) !== undefined) return "match"
  return text.includes("(") ? "unknown" : "mismatch"
}

/** css/custom-property-mismatch: JS/CSS unused or undefined custom properties and JS values vs `@property` syntax. */
export const checkCustomPropertyMismatch = (world: StyleWorld, facts: ScriptFacts, options: CrossLangOptions): CssVerdicts => {
  const out = new Verdicts()
  const cssDefs = new Set<string>()
  const cssReads = new Set<string>()
  for (const sheet of world.all()) {
    for (const { rule } of sheet.rules) {
      for (const decl of rule.declarations) {
        if (decl.property.startsWith("--")) cssDefs.add(decl.property)
        for (const use of variableUses(decl.value)) cssReads.add(use.name)
      }
    }
  }
  const registrations = new Map(world.css.registrations.filter((r) => r.syntax !== undefined).map((r) => [r.name, r]))
  const jsSets = new Set(facts.sets.map((s) => s.name))
  const jsReads = new Set(facts.reads.map((r) => r.name))
  const openSets = facts.openSets.length > 0 || options.hasUnparsedStyles || !world.css.closed
  const openReads = facts.openReads.length > 0 || options.hasUnparsedStyles || !world.css.closed

  for (const item of facts.sets) {
    const site = { file: item.file, line: item.line, subject: item.name }
    const reg = registrations.get(item.name)
    if (reg?.syntax !== undefined && reg.syntax.trim() !== "*" && item.values !== undefined) {
      for (const val of item.values) {
        const res = matchPropertySyntax(reg.syntax, val)
        if (res === "mismatch") {
          out.report({
            ...site,
            severity: "error",
            message: `Script sets '${item.name}' to '${val}', which does not match its @property syntax '${reg.syntax}'.`,
            witness: JSON.stringify({ property: item.name, syntax: reg.syntax, value: val }),
          })
        } else if (res === "unknown") {
          out.report({ ...site, severity: "inconclusive", message: `Cannot match script value '${val}' for '${item.name}' against @property syntax '${reg.syntax}'.` })
        } else out.pass(item.file)
      }
    }
    if (!cssReads.has(item.name) && !jsReads.has(item.name)) {
      if (openReads) {
        out.report({ ...site, severity: "inconclusive", message: `Cannot confirm whether '${item.name}' set in script is read because reads or stylesheets are open.` })
      } else {
        out.report({
          ...site,
          severity: "warning",
          message: `Custom property '${item.name}' is set in script but never read in stylesheets or scripts.`,
          witness: JSON.stringify({ property: item.name, direction: "set-unread" }),
        })
      }
    } else out.pass(item.file)
  }

  for (const item of facts.reads) {
    const site = { file: item.file, line: item.line, subject: item.name }
    if (!cssDefs.has(item.name) && !jsSets.has(item.name) && !registrations.has(item.name)) {
      if (openSets) {
        out.report({ ...site, severity: "inconclusive", message: `Cannot confirm whether '${item.name}' read in script is defined because sets or stylesheets are open.` })
      } else {
        out.report({
          ...site,
          severity: "warning",
          message: `Custom property '${item.name}' is read in script but never defined in stylesheets or scripts.`,
          witness: JSON.stringify({ property: item.name, direction: "read-undefined" }),
        })
      }
    } else out.pass(item.file)
  }
  return out
}

const isDynamicTokens = (tokens: readonly CssToken[]): boolean => tokens.some((t) => isSymbol(t, "("))

const transitionPropertiesOf = (world: StyleWorld, selectorText: string | undefined): { readonly props: Set<string>; readonly hasAll: boolean; readonly open: boolean } => {
  const props = new Set<string>()
  let hasAll = false
  let open = false
  const parsedSelector = selectorText === undefined ? undefined : parseSelectors(selectorText)
  if (selectorText !== undefined && parsedSelector === undefined) return { props, hasAll, open: true }
  for (const sheet of world.all()) {
    for (const { rule } of sheet.rules) {
      if (parsedSelector !== undefined && !rule.selector.some((s) => parsedSelector.some((t) => covers(s.components, t.components) || covers(t.components, s.components)))) continue
      const propDecls = rule.declarations.filter((d) => d.property === "transition" || d.property === "transition-property")
      if (propDecls.length === 0) continue
      const durDecls = rule.declarations.filter((d) => d.property === "transition" || d.property === "transition-duration")
      let activeDuration = false
      let unknownDuration = false
      for (const dur of durDecls) {
        const read = readTransitions("duration", dur.value, dur)
        if (read.kind === "value" && read.value.some((ms) => ms > 0)) activeDuration = true
        else if (read.kind === "unknown" || isDynamicTokens(dur.value)) unknownDuration = true
      }
      if (durDecls.length === 0) unknownDuration = true
      for (const decl of propDecls) {
        const read = readTransitions("property", decl.value, decl)
        if (read.kind === "unknown" || isDynamicTokens(decl.value)) {
          open = true
          continue
        }
        if (read.kind !== "value") continue
        if (!activeDuration && !unknownDuration) continue
        for (const p of read.value) {
          if (p === "none") continue
          if (p === "all") hasAll = true
          else props.add(p.toLowerCase())
        }
        if (unknownDuration) open = true
      }
    }
  }
  return { props, hasAll, open }
}

const animationNamesOf = (world: StyleWorld, selectorText: string | undefined): { readonly names: Set<string>; readonly open: boolean } => {
  const names = new Set<string>()
  let open = false
  const parsedSelector = selectorText === undefined ? undefined : parseSelectors(selectorText)
  if (selectorText !== undefined && parsedSelector === undefined) return { names, open: true }
  for (const sheet of world.all()) {
    for (const { rule } of sheet.rules) {
      if (parsedSelector !== undefined && !rule.selector.some((s) => parsedSelector.some((t) => covers(s.components, t.components) || covers(t.components, s.components)))) continue
      const nameDecls = rule.declarations.filter((d) => d.property === "animation" || d.property === "animation-name")
      if (nameDecls.length === 0) continue
      const durDecls = rule.declarations.filter((d) => d.property === "animation" || d.property === "animation-duration")
      let activeDuration = false
      let unknownDuration = false
      for (const dur of durDecls) {
        const read = animationSlot("duration", dur.value, dur)
        if (read.kind === "value" && read.value.some((ms) => ms > 0)) activeDuration = true
        else if (read.kind === "unknown" || isDynamicTokens(dur.value)) unknownDuration = true
      }
      if (durDecls.length === 0) unknownDuration = true
      for (const decl of nameDecls) {
        const read = animationSlot("name", decl.value, decl)
        if (read.kind === "unknown" || isDynamicTokens(decl.value)) {
          open = true
          continue
        }
        if (read.kind !== "value") continue
        if (!activeDuration && !unknownDuration) continue
        for (const n of read.value) if (typeof n === "string") names.add(n)
        if (unknownDuration) open = true
      }
    }
  }
  return { names, open }
}

/** css/transition-listener-mismatch: `transitionend`/`animationend` listeners filtering for properties or animations no matching CSS rule runs. */
export const checkTransitionListenerMismatch = (world: StyleWorld, facts: ScriptFacts, options: CrossLangOptions): CssVerdicts => {
  const out = new Verdicts()
  const dynamicMotion = facts.motion.length > 0 || options.hasUnparsedStyles || !world.css.closed
  for (const listener of facts.listeners) {
    const site = { file: listener.file, line: listener.line, subject: `${listener.event}:${listener.receiver}` }
    if (listener.openFilter) {
      out.report({ ...site, severity: "inconclusive", message: `Cannot resolve the filtered names in this '${listener.event}' listener.` })
      continue
    }
    const filters = listener.filters ?? []
    if (filters.length === 0) continue
    if (listener.event === "transitionend") {
      const { props, hasAll, open } = transitionPropertiesOf(world, listener.selector)
      for (const target of filters) {
        const key = target.toLowerCase()
        if (hasAll || props.has(key)) out.pass(listener.file)
        else if (open || dynamicMotion) {
          out.report({
            ...site,
            subject: `${listener.event}:${target}`,
            severity: "inconclusive",
            message: `Cannot confirm whether '${target}' transitions for this '${listener.event}' listener because styles or motion are dynamic.`,
          })
        } else {
          out.report({
            ...site,
            subject: `${listener.event}:${target}`,
            severity: "error",
            message: `Listener for 'transitionend' checks propertyName '${target}', which no matching CSS rule transitions.`,
            witness: JSON.stringify({
              event: "transitionend",
              propertyName: target,
              ...(listener.selector ? { selector: listener.selector } : {}),
              transitioned: [...props].sort(),
            }),
          })
        }
      }
    } else {
      const { names, open } = animationNamesOf(world, listener.selector)
      for (const target of filters) {
        if (names.has(target)) out.pass(listener.file)
        else if (open || dynamicMotion) {
          out.report({
            ...site,
            subject: `${listener.event}:${target}`,
            severity: "inconclusive",
            message: `Cannot confirm whether animation '${target}' runs for this '${listener.event}' listener because styles or motion are dynamic.`,
          })
        } else {
          out.report({
            ...site,
            subject: `${listener.event}:${target}`,
            severity: "error",
            message: `Listener for 'animationend' checks animationName '${target}', which no matching CSS rule animates.`,
            witness: JSON.stringify({ event: "animationend", animationName: target, ...(listener.selector ? { selector: listener.selector } : {}), animated: [...names].sort() }),
          })
        }
      }
    }
  }
  return out
}
