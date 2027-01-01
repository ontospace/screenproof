import type * as ts from "../lang/ts"
import type { I18nKeyTerm } from "../check/i18n/types"
import { attributeOfModule, packageBinding } from "./i18n-binding"
import {
  arrayOf,
  asStringParts,
  combine,
  concrete,
  hasKind,
  listOf,
  markOpen,
  opaque,
  position,
  scalar,
  type Adapter,
  type Context,
  type State,
  type StringPart,
  type Translator,
  type Value,
} from "./i18n-model"

type Api = Translator["api"]

const ARRAY_METHODS = new Set(["at", "concat", "every", "filter", "find", "includes", "indexOf", "join", "map", "pop", "push", "slice", "some", "shift", "unshift"])
const STRING_METHODS = new Set([
  "at",
  "charAt",
  "concat",
  "endsWith",
  "includes",
  "indexOf",
  "padEnd",
  "padStart",
  "replace",
  "slice",
  "split",
  "startsWith",
  "substring",
  "toLowerCase",
  "toUpperCase",
  "trim",
  "trimEnd",
  "trimStart",
])
const INHERITED_NAMES = new Set(["__proto__", "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "toString", "valueOf"])

export const prop = async (ctx: Context, state: State, value: Value, name: string): Promise<Value> => {
  if (hasKind(value, "selector")) {
    const selected = state.selectors.get(value.id)
    if (!selected || (value.version !== 0 && value.version !== selected.version)) return opaque("i18next selector accesses a revoked proxy")
    const version = selected.version + 1
    state.selectors.set(value.id, { version, segments: [...selected.segments, name] })
    return { kind: "selector", id: value.id, version }
  }
  if (hasKind(value, "module")) return await attributeOfModule(ctx, state, value.symbol, name)
  if (hasKind(value, "ref")) {
    const data = state.heap.get(value.id)
    if (!data) return opaque("object identity escaped the tracked heap")
    if (data.fields.has(name)) return data.fields.get(name)
    if (data.open) return opaque(data.open)
    if (data.collection?.kind === "set") {
      if (name === "size") return data.collection.values.length
      if (name === "has" || name === "add" || name === "delete" || name === "clear") return { kind: "native", receiver: value, name }
    }
    if (data.length !== undefined) {
      if (name === "length") return data.length
      if (ARRAY_METHODS.has(name)) return { kind: "native", receiver: value, name }
    }
    return INHERITED_NAMES.has(name) ? opaque(`inherited property "${name}"`) : undefined
  }
  if (hasKind(value, "opaque")) return opaque(value.reason, value.translation)
  if (hasKind(value, "translator")) {
    if (value.api === "next-intl" && (name === "rich" || name === "markup" || name === "raw")) return value
    if (value.api === "next-intl" && name === "has") return { kind: "native", receiver: value, name }
    return undefined
  }
  if (hasKind(value, "adapter")) return adapterProperty(value, name)
  if (typeof value === "string" || hasKind(value, "string")) {
    if (typeof value === "string" && name === "length") return value.length
    if (STRING_METHODS.has(name)) return { kind: "native", receiver: value, name }
    if (typeof value === "string" && /^(?:0|[1-9]\d*)$/.test(name)) return value[Number(name)]
  }
  return undefined
}

const adapterProperty = (value: Adapter, name: string): Value => {
  if (value.packageName === "standard") return { ...value, name: `${value.name}.${name}` }
  if (value.packageName === "ambient") {
    if (value.name === "i18next" && name === "t") return { kind: "translator", api: "ambient", namespaces: [], prefix: "" }
    if (value.name === "intl" && name === "formatMessage") return { kind: "translator", api: "react-intl", namespaces: [], prefix: "" }
  }
  if (value.packageName === "react-intl" && value.name === "intl" && name === "formatMessage") {
    return { kind: "translator", api: "react-intl", namespaces: [], prefix: "" }
  }
  if (value.packageName === "i18next" && (value.name === "instance" || value.name === undefined)) {
    if (name === "t") return { kind: "translator", api: "i18next", namespaces: [], prefix: "", instance: value.instance }
    if (name === "default") return value
    return { ...value, name }
  }
  return value.name === undefined ? packageBinding(value.packageName, name) : opaque(`unmodeled property "${name}" of ${value.packageName}.${value.name}`)
}

const strings = (state: State, input: Value): string[] | undefined => {
  if (input === undefined) return []
  const value = concrete(state, input)
  if (typeof value === "string") return [value]
  const list = listOf(state, value)
  return list?.every((item): item is string => typeof item === "string") ? list : undefined
}

const strOption = async (ctx: Context, state: State, options: Value, name: string): Promise<Value> =>
  options === undefined ? undefined : concrete(state, await prop(ctx, state, options, name))

const makeTranslator = (
  ctx: Context,
  state: State,
  api: Api,
  namespace: Value = undefined,
  prefixValue: Value = undefined,
  localeValue: Value = undefined,
  multiNamespace = true,
  instance?: number
): Translator => {
  const namespaces = strings(state, namespace)
  const locales = strings(state, localeValue === null ? undefined : localeValue)
  const prefix = concrete(state, prefixValue)
  const reason = !namespaces
    ? "namespace is outside the finite string language"
    : !locales
      ? "locale is outside the finite string language"
      : prefix !== undefined && typeof prefix !== "string"
        ? "keyPrefix is outside the finite string language"
        : undefined
  return {
    kind: "translator",
    api,
    namespaces: namespaces?.slice(0, multiNamespace ? undefined : 1) ?? [],
    prefix: typeof prefix === "string" ? prefix : "",
    ...(locales?.length ? { locales } : {}),
    ...(reason ? { reason } : {}),
    ...(instance === undefined ? {} : { instance }),
  }
}

const translationOptions = async (ctx: Context, state: State, translator: Translator, options: Value) => {
  const instance = translator.instance ?? 0
  const config = state.configurations.get(instance)
  if (hasKind(config, "opaque")) return undefined
  const configuredNamespace = await strOption(ctx, state, config, "defaultNS")
  const namespaces = strings(state, await strOption(ctx, state, options, "ns")) ?? (options === undefined ? [] : undefined)
  const fallbackNamespaces = strings(state, (await strOption(ctx, state, config, "fallbackNS")) === false ? undefined : await strOption(ctx, state, config, "fallbackNS"))
  const defaultNamespaces = strings(state, configuredNamespace === false ? undefined : (configuredNamespace ?? (await strOption(ctx, state, config, "ns"))))
  const localeValue = (await strOption(ctx, state, options, "lngs")) ?? (await strOption(ctx, state, options, "lng"))
  const locales = strings(state, localeValue)
  const rawPrefix = await strOption(ctx, state, options, "keyPrefix")
  const nsSeparator = (await strOption(ctx, state, options, "nsSeparator")) ?? (await strOption(ctx, state, config, "nsSeparator")) ?? ":"
  const explicitKeySeparator = (await strOption(ctx, state, options, "keySeparator")) ?? (await strOption(ctx, state, config, "keySeparator"))
  const explicitNsSeparator = (await strOption(ctx, state, options, "nsSeparator")) ?? (await strOption(ctx, state, config, "nsSeparator"))
  const keySeparator = explicitKeySeparator ?? "."
  const configuredNs = strings(state, await strOption(ctx, state, config, "ns")) ?? []
  const context = await strOption(ctx, state, options, "context")
  const contextSeparator = (await strOption(ctx, state, config, "contextSeparator")) ?? "_"
  const returnObjects = (await strOption(ctx, state, options, "returnObjects")) ?? (await strOption(ctx, state, config, "returnObjects"))
  if (
    !namespaces ||
    !fallbackNamespaces ||
    !defaultNamespaces ||
    !locales ||
    (rawPrefix !== undefined && typeof rawPrefix !== "string") ||
    (nsSeparator !== false && typeof nsSeparator !== "string") ||
    keySeparator !== "." ||
    typeof contextSeparator !== "string" ||
    (context !== undefined && typeof context !== "string" && typeof context !== "number") ||
    (returnObjects !== undefined && returnObjects !== false)
  )
    return undefined
  const boundNamespaces = namespaces.length
    ? namespaces
    : translator.namespaces.length
      ? translator.namespaces
      : configuredNamespace === undefined
        ? defaultNamespaces.slice(0, 1)
        : defaultNamespaces
  return {
    prefix: rawPrefix ?? translator.prefix,
    namespaces: boundNamespaces.length ? boundNamespaces : [""],
    fallbackNamespaces,
    nsSeparator,
    keySeparator,
    configuredNs,
    explicitSeparators: explicitKeySeparator !== undefined || explicitNsSeparator !== undefined,
    context: context === undefined || context === "" ? "" : `${contextSeparator}${context}`,
    locales: locales.length ? locales : translator.locales,
  }
}

const i18nextKeyTerms = (parts: readonly StringPart[], options: NonNullable<Awaited<ReturnType<typeof translationOptions>>>): readonly (readonly StringPart[])[] => {
  const { nsSeparator, keySeparator, context, namespaces, fallbackNamespaces, prefix } = options
  const separator = keySeparator || "."
  const qualified = prefix ? [`${prefix}${separator}`, ...parts] : parts
  const selected = combine(qualified)
  const keyParts = typeof selected === "string" ? [selected] : selected.parts
  let chosenNamespaces = namespaces
  let rest = keyParts
  if (nsSeparator && typeof keyParts[0] === "string") {
    const initial = keyParts[0]
    const index = initial.indexOf(nsSeparator)
    const punctuation = (part: string): boolean => [...part].some((char) => " ,?!;".includes(char) && !nsSeparator.includes(char) && !separator.includes(char))
    const prefixEnd = initial.indexOf(separator)
    const naturalLanguage = !options.explicitSeparators && punctuation(initial) && !(prefixEnd > 0 && !punctuation(initial.slice(0, prefixEnd)))
    if (index >= 0 && !naturalLanguage && !initial.includes("$t(")) {
      const first = initial.slice(0, index)
      if (nsSeparator !== separator || options.configuredNs.includes(first)) {
        chosenNamespaces = [first]
        rest = [
          initial
            .slice(index + nsSeparator.length)
            .split(nsSeparator)
            .join(separator),
          ...keyParts.slice(1),
        ]
      }
    }
  }
  return [...chosenNamespaces, ...fallbackNamespaces].flatMap((ns) => {
    const binding = ns && ns !== "translation" ? [`${ns}.`, ...rest] : rest
    return context ? [[...binding, context], binding] : [binding]
  })
}

const translationCallOptions = (args: readonly Value[]): Value => (typeof args[1] === "string" ? args[2] : args[1] === null ? undefined : args[1])

export const selectorKey = async (ctx: Context, state: State, translator: Translator, value: Value, args: readonly Value[]): Promise<Value> => {
  if (!hasKind(value, "selector")) return opaque("selector did not return a translation resource path")
  const selected = state.selectors.get(value.id)
  if (!selected || (value.version !== 0 && selected.version !== value.version)) return opaque("selector returned a revoked translation resource path")
  const config = state.configurations.get(translator.instance ?? 0)
  const options = translationCallOptions(args)
  const explicit = strings(state, await strOption(ctx, state, options, "ns")) ?? []
  const scope = explicit.length ? explicit : (translator.selectorNamespaces ?? translator.namespaces)
  const strict = (await strOption(ctx, state, options, "enableSelector")) === "strict" || (await strOption(ctx, state, config, "enableSelector")) === "strict"
  const keySeparator = (await strOption(ctx, state, options, "keySeparator")) || (await strOption(ctx, state, config, "keySeparator")) || "."
  const nsSeparator = (await strOption(ctx, state, options, "nsSeparator")) ?? (await strOption(ctx, state, config, "nsSeparator")) ?? ":"
  if (typeof keySeparator !== "string" || (typeof nsSeparator !== "string" && nsSeparator !== false)) return opaque("selector separators are unresolved")
  const [first, ...tail] = selected.segments
  if (first && tail.length && nsSeparator && (strict ? scope : scope.slice(1)).includes(first)) return first + nsSeparator + tail.join(keySeparator)
  return selected.segments.join(keySeparator)
}

const lowerKeyTerm = (state: State, term: readonly StringPart[]): I18nKeyTerm =>
  term.map((part) => (typeof part === "string" ? part : { input: part.input, excludes: [...(state.constraints.get(part.input)?.excludes ?? [])] }))

export const nextIntlHas = (state: State, translator: Translator, key: Value): Value => {
  if (translator.reason || (typeof key !== "string" && !hasKind(key, "string"))) return opaque("next-intl has lookup uses an unresolved translation key")
  const prefix = translator.namespaces[0] ? [`${translator.namespaces[0]}.`] : []
  const term = lowerKeyTerm(state, [...prefix, ...asStringParts(state, key)!])
  const locale = translator.locales?.[0]
  return { kind: "condition", formula: { kind: "catalog", guard: { term, ...(locale !== undefined ? { locale } : {}) } } }
}

const recordTranslation = async (ctx: Context, state: State, node: ts.Node, translator: Translator, args: readonly Value[], callee: string): Promise<void> => {
  if (!ctx.execution.activeFiles.has(node.getSourceFile())) return
  const site = { ...position(ctx, node), callee }
  if (translator.reason) {
    markOpen(ctx, node, `Cannot resolve translation call: ${translator.reason}.`, callee)
    return
  }
  if (translator.api === "i18next" && (args[0] === null || args[0] === undefined)) return
  const raw = translator.api === "react-intl" ? await prop(ctx, state, args[0], "id") : args[0]
  const keys = translator.api === "i18next" ? (listOf(state, raw) ?? [raw]) : [raw]
  const passedOptions = translationCallOptions(args)
  const options = translator.api === "i18next" ? await translationOptions(ctx, state, translator, passedOptions) : undefined
  if (translator.api === "i18next" && !options) {
    markOpen(ctx, node, "Cannot resolve the i18next locale, namespace, prefix, key separators or object-return options.", callee)
    return
  }
  const terms: (readonly StringPart[])[] = []
  let incomplete: string | undefined
  for (const rawKey of keys) {
    const key = translator.api === "i18next" && scalar(rawKey) ? String(rawKey) : rawKey
    if (typeof key !== "string" && !hasKind(key, "string")) {
      incomplete ??= hasKind(key, "opaque") ? key.reason : "translation key is outside the string language"
      continue
    }
    const parts = asStringParts(state, key)!
    if (options) {
      const firstSymbolic = parts.findIndex((part) => typeof part !== "string")
      const separator = options.nsSeparator
      if (firstSymbolic >= 0 && separator && (separator.includes("x") || parts.slice(firstSymbolic + 1).some((part) => typeof part === "string" && part.includes(separator)))) {
        incomplete ??= "a dynamic namespace separator cannot be reduced to a fixed lookup"
        continue
      }
      terms.push(...i18nextKeyTerms(parts, options))
    } else terms.push(translator.namespaces[0] ? [`${translator.namespaces[0]}.`, ...parts] : parts)
  }
  if (incomplete) markOpen(ctx, node, `Cannot fully lower translation key: ${incomplete}.`, callee)
  if (!terms.length) {
    if (!incomplete) markOpen(ctx, node, "Translation call contains no candidate keys.", callee)
    return
  }
  const constants: string[] = []
  const symbolic: I18nKeyTerm[] = []
  for (const term of terms) {
    if (term.every((part) => typeof part === "string")) constants.push(term.join(""))
    else symbolic.push(lowerKeyTerm(state, term))
  }
  const locales = options?.locales ?? translator.locales
  const countValue = await strOption(ctx, state, passedOptions, "count")
  const ordinal = await strOption(ctx, state, passedOptions, "ordinal")
  const config = state.configurations.get(translator.instance ?? 0)
  const returnEmptyString = (await strOption(ctx, state, passedOptions, "returnEmptyString")) ?? (await strOption(ctx, state, config, "returnEmptyString"))
  const pluralOptions =
    translator.api === "i18next"
      ? {
          ...(countValue !== undefined && typeof countValue !== "string" ? { plural: ordinal === true ? ("ordinal" as const) : ("cardinal" as const) } : {}),
          ...(typeof returnEmptyString === "boolean" ? { emptyStringResolves: returnEmptyString } : {}),
        }
      : {}
  const use = {
    site,
    api: translator.api,
    ...pluralOptions,
    keys: [...new Set(constants)],
    ...(symbolic.length ? { symbolicKeys: symbolic } : {}),
    inputs: Object.fromEntries(state.inputs),
    ...(state.guards.length ? { guards: state.guards } : {}),
    path: state.path,
    ...(locales?.length ? { locales } : {}),
    ...(incomplete || state.provisional ? { provisional: true } : {}),
  }
  const identity = JSON.stringify([site.file, site.line, site.column, use.keys, symbolic, locales, use.guards])
  const earlier = ctx.execution.uses.get(identity)
  if (!earlier || (earlier.provisional && !use.provisional)) ctx.execution.uses.set(identity, use)
}

export const callTranslation = async (ctx: Context, state: State, node: ts.Node, value: Translator, args: readonly Value[], callee: string): Promise<Value> => {
  await recordTranslation(ctx, state, node, value, args, callee)
  return opaque("translation text depends on the runtime locale")
}

const makeI18nextInstance = (id: number): Adapter => ({ kind: "adapter", packageName: "i18next", name: "instance", instance: id })

export const callI18nAdapter = async (
  ctx: Context,
  state: State,
  node: ts.Node,
  adapter: Adapter,
  args: readonly Value[],
  callee: string
): Promise<Value | { readonly kind: "unhandled" }> => {
  const { packageName, name, instance } = adapter
  if (packageName === "ambient" && name === "t") return await callTranslation(ctx, state, node, makeTranslator(ctx, state, "ambient"), args, callee)
  if (packageName === "i18next") {
    if (name === "t") return await callTranslation(ctx, state, node, makeTranslator(ctx, state, "i18next", undefined, undefined, undefined, true, instance), args, callee)
    if (name === "getFixedT") return makeTranslator(ctx, state, "i18next", args[1], args[2], args[0], true, instance)
    if (name === "createInstance" || name === "cloneInstance") {
      const id = ctx.execution.nextId++
      if (name === "cloneInstance" && state.configurations.has(instance ?? 0)) state.configurations.set(id, state.configurations.get(instance ?? 0))
      if (args[0] !== undefined) state.configurations.set(id, args[0])
      return makeI18nextInstance(id)
    }
    if (name === "init") {
      state.configurations.set(instance ?? 0, args[0])
      return { kind: "promise", value: makeTranslator(ctx, state, "i18next", undefined, undefined, undefined, true, instance) }
    }
    if (name === "use") return makeI18nextInstance(instance ?? 0)
  }
  if (packageName === "react-i18next" && name === "useTranslation") {
    const translationOptionsValue = args[1]
    const fixed = await prop(ctx, state, translationOptionsValue, "i18n")
    const instanceId = hasKind(fixed, "adapter") && fixed.packageName === "i18next" ? (fixed.instance ?? 0) : 0
    const automatic = makeTranslator(
      ctx,
      state,
      "i18next",
      args[0],
      await prop(ctx, state, translationOptionsValue, "keyPrefix"),
      await prop(ctx, state, translationOptionsValue, "lng"),
      (await prop(ctx, state, translationOptionsValue, "nsMode")) === "fallback",
      instanceId
    )
    const t = { ...automatic, selectorNamespaces: strings(state, args[0]) }
    const i18n = makeI18nextInstance(instanceId)
    const ref = arrayOf(ctx, state, [t, i18n, opaque("react-i18next ready state")])
    const fields = state.heap.get(ref.id)!.fields
    fields.set("t", t)
    fields.set("i18n", i18n)
    fields.set("ready", fields.get("2"))
    return ref
  }
  if ((packageName === "next-intl" || packageName === "next-intl/server") && (name === "useTranslations" || name === "getTranslations")) {
    const input = args[0]
    const options = hasKind(input, "ref") ? input : undefined
    const translator = makeTranslator(ctx, state, "next-intl", options ? await prop(ctx, state, options, "namespace") : input, undefined, await prop(ctx, state, options, "locale"))
    return name === "getTranslations" ? { kind: "promise", value: translator } : translator
  }
  if (packageName === "react-intl") {
    if (name === "useIntl" || name === "createIntl") return { kind: "adapter", packageName, name: "intl" }
    if (name === "defineMessage" || name === "defineMessages") return args[0]
  }
  return { kind: "unhandled" }
}
