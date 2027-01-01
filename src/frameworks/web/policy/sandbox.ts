import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { type Csp, words } from "./csp"
import { SANDBOX, seq, set, term, textTerm, type PolicySink } from "./model"
import type { PolicyOptions } from "./options"

export type Capability = "Scripts" | "SameOrigin" | "Forms" | "Popups" | "PopupWithoutSandbox" | "Modals" | { readonly topNavigation: boolean }
export type Layers = readonly ReadonlySet<string>[]

const known = new Set([
  "allow-downloads",
  "allow-forms",
  "allow-modals",
  "allow-orientation-lock",
  "allow-pointer-lock",
  "allow-popups",
  "allow-popups-to-escape-sandbox",
  "allow-presentation",
  "allow-same-origin",
  "allow-scripts",
  "allow-storage-access-by-user-activation",
  "allow-top-navigation",
  "allow-top-navigation-by-user-activation",
  "allow-top-navigation-to-custom-protocols",
])

const asciiLower = (text: string): string => [...text].map((char) => (char >= "A" && char <= "Z" ? char.toLowerCase() : char)).join("")

export const tokens = (raw: string): ReadonlySet<string> =>
  new Set(
    words(raw)
      .map(asciiLower)
      .filter((token) => known.has(token))
  )

export const sandboxLayers = (configuration: readonly string[] | undefined, csp: readonly Csp[]): Layers | undefined =>
  configuration === undefined
    ? undefined
    : [
        ...configuration.map(tokens),
        ...csp.flatMap((policy) => (policy.sandbox === undefined ? [] : [new Set(policy.sandbox.map(asciiLower).filter((token) => known.has(token)))])),
      ]

export const childSandbox = (parent: Layers | undefined, attribute: string | undefined): Layers | undefined =>
  parent === undefined ? undefined : attribute === undefined ? parent : [tokens(attribute), ...parent]

const permissionTokens: Readonly<Record<Exclude<Capability, object | "Modals">, string>> = {
  Scripts: "allow-scripts",
  SameOrigin: "allow-same-origin",
  Forms: "allow-forms",
  Popups: "allow-popups",
  PopupWithoutSandbox: "allow-popups-to-escape-sandbox",
}

export const permits = (layers: Layers, capability: Capability): boolean =>
  layers.every((layer) => {
    if (typeof capability === "object") return layer.has("allow-top-navigation") || (capability.topNavigation && layer.has("allow-top-navigation-by-user-activation"))
    if (capability === "Modals") return layer.has("allow-modals") && layer.has("allow-same-origin")
    return layer.has(permissionTokens[capability])
  })

const layersTerm = (layers: Layers): string => seq(layers.map((layer) => set([...layer].map(textTerm))))
const modelOf = (layers: Layers): readonly (readonly string[])[] => layers.map((layer) => [...layer])
const capabilityTerm = (capability: Capability): string => (typeof capability === "object" ? term("TopNavigation", capability.topNavigation) : capability)

export const capabilityCheck = (sink: PolicySink, layers: Layers | undefined, capability: Capability, operation: string, node: Node): boolean => {
  if (layers === undefined) {
    sink.issue(SANDBOX, node, "Declare the document's sandboxLayers to check this operation against its effective sandbox flags.")
    throw new Boundary("The sandbox layers for this browsing context are unavailable.", node)
  }
  sink.observe(
    SANDBOX,
    node,
    operation,
    term("SandboxPermits", layersTerm(layers), capabilityTerm(capability)),
    `The effective sandbox permits the capability requested by ${operation}.`,
    `The effective sandbox blocks the capability requested by ${operation}.`,
    { operation, capability, layers: modelOf(layers) }
  )
  return permits(layers, capability)
}

export const frameCheck = (sink: PolicySink, layers: Layers | undefined, options: PolicyOptions, navigation: string, receiver: number, node: Node): void => {
  if (!options.requireOpaqueFrameOrigin && !options.requireBlockedFrameScripts) return
  if (layers === undefined) {
    sink.issue(SANDBOX, node, "The frame's inherited sandbox flags are unavailable.")
    return
  }
  sink.observe(
    SANDBOX,
    node,
    "frame restrictions",
    term("FramesConform", layersTerm(layers), options.requireBlockedFrameScripts, options.requireOpaqueFrameOrigin),
    "The frame retains the explicitly required sandbox restrictions after navigation.",
    "The frame's effective sandbox flags do not retain the explicitly required restrictions.",
    { receiver, navigation, layers: modelOf(layers), requireOpaqueOrigin: options.requireOpaqueFrameOrigin, requireBlockedScripts: options.requireBlockedFrameScripts }
  )
}

const separators = new Set([" ", "\t", "\r", "\n", "\f", "=", ","])
const digit = (char: string | undefined): boolean => char !== undefined && char >= "0" && char <= "9"

const booleanFeature = (value: string | undefined): boolean => {
  if (value === undefined) return false
  if (value === "" || value === "yes" || value === "true") return true
  let position = value[0] === "+" || value[0] === "-" ? 1 : 0
  while (digit(value[position])) {
    if (value[position] !== "0") return true
    position += 1
  }
  return false
}

export const openerFeatures = (input: string): { readonly noopener: boolean; readonly noreferrer: boolean } => {
  const features = new Map<string, string>()
  let position = 0
  while (position < input.length) {
    while (position < input.length && separators.has(input[position]!)) position += 1
    const from = position
    while (position < input.length && !separators.has(input[position]!)) position += 1
    const name = asciiLower(input.slice(from, position))
    while (position < input.length && input[position] !== "=" && input[position] !== "," && separators.has(input[position]!)) position += 1
    let value = ""
    if (position < input.length && separators.has(input[position]!)) {
      while (position < input.length && input[position] !== "," && separators.has(input[position]!)) position += 1
      const valueFrom = position
      while (position < input.length && !separators.has(input[position]!)) position += 1
      value = asciiLower(input.slice(valueFrom, position))
    }
    if (name !== "") features.set(name, value)
  }
  return { noopener: booleanFeature(features.get("noopener")), noreferrer: booleanFeature(features.get("noreferrer")) }
}

export const openerCheck = (sink: PolicySink, options: PolicyOptions, target: string, url: string, featureString: string, node: Node): boolean | undefined => {
  const { noopener, noreferrer } = openerFeatures(featureString)
  if (!options.requireNoOpener) return noopener || noreferrer || options.popupSeparatesGroup
  if (options.popupSeparatesGroup === undefined && !noopener && !noreferrer) {
    sink.issue(SANDBOX, node, "Declare popupSeparatesGroup when the auxiliary window's opener policy is not fixed by its features.")
    return undefined
  }
  const separates = options.popupSeparatesGroup === true
  sink.observe(
    SANDBOX,
    node,
    "auxiliary opener isolation",
    term("OpenerConforms", true, true, noopener, noreferrer, separates),
    "The auxiliary browsing context meets the declared opener isolation requirement.",
    "The auxiliary browsing context does not meet the declared opener isolation requirement.",
    { target, url, features: featureString, noopener, noreferrer, separatesGroup: separates }
  )
  return noopener || noreferrer || separates
}
