import { URL } from "node:url"
import type { AnalysisInput } from "../../../kernel/analysis"
import { ACTIVATION, BFCACHE, COOKIE, SANDBOX, TRUSTED } from "./model"

type UnknownRecord = Readonly<Record<string, unknown>>
export type ActivationApi = "window.open" | "navigator.clipboard.write" | "Element.requestFullscreen" | "showPicker" | "PaymentRequest.show"
export type Gate = "requires" | "consumes" | "permission" | "optional-consumption"
export type Exposure = "unavailable" | "always" | "isolated"

export interface InputEvent {
  readonly type: string
  readonly target: string
  readonly activation: boolean
  readonly delayMs: number
}

export interface ActivationOptions {
  readonly durationMs: number | undefined
  readonly gate: Readonly<Partial<Record<ActivationApi, Gate>>>
  readonly inputs: readonly InputEvent[]
  readonly inputsDeclared: boolean
  readonly entries: ReadonlySet<string>
  readonly timerSlackMs: readonly number[] | undefined
  readonly networkDelayMs: readonly number[] | undefined
  readonly apiCompletionDelayMs: Readonly<Partial<Record<ActivationApi, readonly number[]>>>
  readonly fullscreenAllowed: boolean | undefined
  readonly pickerRendered: boolean | undefined
  readonly pickerSameOrigin: boolean | undefined
  readonly paymentSupported: boolean
}

export interface CookieContext {
  readonly secureTransport: boolean
  readonly sameSiteContext: boolean
  readonly browserAllows: boolean
  readonly honorsPartitioned: boolean
  readonly opaqueOrigin: boolean
  readonly emptyJar: boolean
}

export type Isolation =
  | { readonly isolated: boolean }
  | {
      readonly secure: boolean
      readonly openerPolicy: string
      readonly embedderPolicy: string
      readonly permissionGranted: boolean
      readonly loadedWithPolicy: boolean
    }

export interface BfcacheOptions {
  readonly unloadBlocks: boolean | undefined
  readonly restore: boolean
  readonly restoreDeclared: boolean
  readonly socketNeedsReconnect: boolean | undefined
  readonly socketStateOnRestore: "closed" | "stale-open"
  readonly socketsBlock: boolean | undefined
  readonly endpoints: ReadonlySet<string>
  readonly responseStatus: number | undefined
  readonly awayMs: number | undefined
}

export interface PolicyOptions {
  readonly base: URL | undefined
  readonly activation: ActivationOptions
  readonly supportsTypes: boolean | undefined
  readonly enforcedCsp: readonly string[] | undefined
  readonly reportOnlyCsp: readonly string[] | undefined
  readonly noDefaultPolicy: boolean | undefined
  readonly sandboxLayers: readonly string[] | undefined
  readonly nestedDocument: boolean
  readonly requireOpaqueFrameOrigin: boolean
  readonly requireBlockedFrameScripts: boolean
  readonly requireNoOpener: boolean
  readonly popupSeparatesGroup: boolean | undefined
  readonly cookie: CookieContext | undefined
  readonly responseEntries: ReadonlySet<string>
  readonly responseTopNavigation: boolean
  readonly exposure: Exposure | undefined
  readonly isolation: Isolation | undefined
  readonly bfcache: BfcacheOptions
  readonly errors: ReadonlyMap<string, string>
}

const object = (value: unknown): UnknownRecord | undefined => (typeof value === "object" && value !== null && !Array.isArray(value) ? (value as UnknownRecord) : undefined)

const boolean = (value: unknown): boolean | undefined => (typeof value === "boolean" ? value : undefined)
const string = (value: unknown): string | undefined => (typeof value === "string" ? value : undefined)
const strings = (value: unknown): readonly string[] | undefined => (Array.isArray(value) && value.every((entry) => typeof entry === "string") ? (value as string[]) : undefined)
const milliseconds = (value: unknown): number | undefined => (typeof value === "number" && Number.isSafeInteger(value) && value >= 0 && value <= 2_147_483_647 ? value : undefined)

const timeChoices = (value: unknown): readonly number[] | undefined => {
  const scalar = milliseconds(value)
  if (scalar !== undefined) return [scalar]
  if (!Array.isArray(value) || value.length === 0 || value.length > 12 || !value.every((entry) => milliseconds(entry) !== undefined)) return undefined
  return [...new Set(value as number[])].sort((a, b) => a - b)
}

const apiNames: readonly ActivationApi[] = ["window.open", "navigator.clipboard.write", "Element.requestFullscreen", "showPicker", "PaymentRequest.show"]
const gateOf = (value: unknown): Gate | undefined =>
  value === "requires" || value === "consumes" || value === "permission" || value === "optional-consumption" ? value : undefined

const readInputs = (value: unknown): InputEvent[] | undefined => {
  if (!Array.isArray(value) || value.length > 12) return undefined
  const result: InputEvent[] = []
  for (const entry of value) {
    const input = object(entry)
    if (!input || typeof input.type !== "string" || input.type === "") return undefined
    const { type } = input
    const target = input.target === undefined ? "window" : string(input.target)
    const activation = input.activation === undefined ? false : boolean(input.activation)
    const delayMs = input.delayMs === undefined ? 0 : milliseconds(input.delayMs)
    if (target === undefined || target === "" || activation === undefined || delayMs === undefined) return undefined
    result.push({ type, target, activation, delayMs })
  }
  return result
}

const readCookie = (value: unknown): CookieContext | undefined => {
  const input = object(value)
  if (!input) return undefined
  const { secureTransport, sameSiteContext, browserAllows, honorsPartitioned, opaqueOrigin, emptyJar } = input
  if (
    typeof secureTransport !== "boolean" ||
    typeof sameSiteContext !== "boolean" ||
    typeof browserAllows !== "boolean" ||
    typeof honorsPartitioned !== "boolean" ||
    (opaqueOrigin !== undefined && typeof opaqueOrigin !== "boolean") ||
    (emptyJar !== undefined && typeof emptyJar !== "boolean")
  )
    return undefined
  return { secureTransport, sameSiteContext, browserAllows, honorsPartitioned, opaqueOrigin: opaqueOrigin === true, emptyJar: emptyJar === true }
}

const isolationOf = (input: UnknownRecord | undefined): Isolation | undefined => {
  if (!input) return undefined
  if (typeof input.crossOriginIsolated === "boolean") return { isolated: input.crossOriginIsolated }
  const policy = object(input.isolationPolicy)
  if (!policy) return undefined
  const { secure, openerPolicy, embedderPolicy, permissionGranted, loadedWithPolicy } = policy
  if (
    typeof secure !== "boolean" ||
    typeof openerPolicy !== "string" ||
    typeof embedderPolicy !== "string" ||
    typeof permissionGranted !== "boolean" ||
    typeof loadedWithPolicy !== "boolean"
  )
    return undefined
  return { secure, openerPolicy, embedderPolicy, permissionGranted, loadedWithPolicy }
}

const readBase = (raw: unknown): URL | undefined => {
  if (typeof raw !== "string") return undefined
  try {
    const url = new URL(raw)
    return (url.protocol === "http:" || url.protocol === "https:") && url.username === "" && url.password === "" ? url : undefined
  } catch {
    return undefined
  }
}

export const readOptions = (opts: AnalysisInput): PolicyOptions => {
  const activation = opts.options?.get(ACTIVATION)
  const sandbox = opts.options?.get(SANDBOX)
  const trusted = opts.options?.get(TRUSTED)
  const cookie = opts.options?.get(COOKIE)
  const bfcache = opts.options?.get(BFCACHE)
  const errors = new Map<string, string>()
  const locations = [sandbox?.baseUrl, trusted?.baseUrl, activation?.baseUrl, bfcache?.baseUrl, cookie?.baseUrl].filter((url) => url !== undefined)
  const declared = locations.map(readBase)
  const base = declared[0]
  if (declared.some((url) => url === undefined || url.href !== base?.href)) {
    for (const rule of [ACTIVATION, SANDBOX, TRUSTED, COOKIE, BFCACHE]) errors.set(rule, "Declare one consistent absolute HTTP or HTTPS baseUrl for this document profile.")
  }
  const rawDuration = activation?.activationDurationMs
  const durationMs = typeof rawDuration === "number" && Number.isFinite(rawDuration) && 0 < rawDuration && rawDuration <= 2_147_483_647 ? rawDuration : undefined
  const rawGates = object(activation?.gates)
  const rawCompletion = object(activation?.apiCompletionDelayMs)
  const gate: Partial<Record<ActivationApi, Gate>> = {}
  const apiCompletionDelayMs: Partial<Record<ActivationApi, readonly number[]>> = {}
  for (const api of apiNames) {
    const value = gateOf(rawGates?.[api])
    const completion = timeChoices(rawCompletion?.[api])
    if (rawCompletion?.[api] !== undefined && completion === undefined) errors.set(ACTIVATION, `Invalid API completion delay for ${api}.`)
    if (completion !== undefined) apiCompletionDelayMs[api] = completion
    if (value === undefined && rawGates?.[api] !== undefined) errors.set(ACTIVATION, `Invalid activation gate for ${api}.`)
    if (value !== undefined) {
      if (
        ((api === "showPicker" || api === "Element.requestFullscreen") && value !== "consumes") ||
        (api === "navigator.clipboard.write" && value !== "permission" && value !== "requires") ||
        (api === "PaymentRequest.show" && value !== "consumes" && value !== "optional-consumption")
      )
        errors.set(ACTIVATION, `The selected activation gate does not match the standard API behavior for ${api}.`)
      gate[api] = value
    }
  }
  if (activation?.gates !== undefined && rawGates === undefined) errors.set(ACTIVATION, "The gates option must be a record.")
  if (activation?.apiCompletionDelayMs !== undefined && rawCompletion === undefined) errors.set(ACTIVATION, "The apiCompletionDelayMs option must be a record.")
  if (activation?.activationDurationMs !== undefined && durationMs === undefined)
    errors.set(ACTIVATION, "Declare a positive activationDurationMs for the selected browser profile.")
  const networkDelayMs = timeChoices(activation?.networkDelayMs)
  const timerSlackMs = timeChoices(activation?.timerSlackMs)
  const inputs = readInputs(activation?.inputEvents)
  const entries = strings(activation?.activatedEntries)
  if ((activation?.networkDelayMs !== undefined && networkDelayMs === undefined) || (activation?.timerSlackMs !== undefined && timerSlackMs === undefined))
    errors.set(ACTIVATION, "Declare nonnegative integer millisecond timings or a finite list of timings.")
  if (activation?.inputEvents !== undefined && inputs === undefined) errors.set(ACTIVATION, "Invalid inputEvents profile.")
  if (activation?.activatedEntries !== undefined && entries === undefined) errors.set(ACTIVATION, "activatedEntries must contain local exported entry names.")
  const trustedCsp = strings(trusted?.enforcedCsp)
  const inheritedCsp = strings(sandbox?.enforcedCsp)
  const enforcedCsp = trustedCsp === undefined && inheritedCsp === undefined ? undefined : [...new Set([...(trustedCsp ?? []), ...(inheritedCsp ?? [])])]
  const reportOnlyCsp = strings(trusted?.reportOnlyCsp)
  if (sandbox?.enforcedCsp !== undefined && inheritedCsp === undefined) errors.set(SANDBOX, "Declare enforce-mode CSP policies as an array of serialized policies.")
  const sandboxLayers = strings(sandbox?.sandboxLayers)
  if ((trusted?.enforcedCsp !== undefined && trustedCsp === undefined) || (trusted?.reportOnlyCsp !== undefined && reportOnlyCsp === undefined))
    errors.set(TRUSTED, "Declare CSP policies as an array of serialized policies.")
  if (sandbox?.sandboxLayers !== undefined && sandboxLayers === undefined) errors.set(SANDBOX, "sandboxLayers must contain serialized HTML sandbox token sets.")
  const exposure = cookie?.sharedArrayBufferExposure
  if (exposure !== undefined && exposure !== "isolated" && exposure !== "always" && exposure !== "unavailable") errors.set(COOKIE, "Invalid sharedArrayBufferExposure profile.")
  const cookieContext = readCookie(cookie?.cookieContext)
  if (cookie?.cookieContext !== undefined && cookieContext === undefined) errors.set(COOKIE, "The cookieContext profile is incomplete.")
  const endpoints = new Set<string>()
  const targets = strings(bfcache?.revalidateUrls)
  if (bfcache?.revalidateUrls !== undefined && targets === undefined) errors.set(BFCACHE, "revalidateUrls must contain HTTP or HTTPS URLs.")
  for (const raw of targets ?? []) {
    try {
      const url = new URL(raw, base)
      if (url.protocol !== "https:" && url.protocol !== "http:") throw new Error()
      url.hash = ""
      endpoints.add(url.href)
    } catch {
      errors.set(BFCACHE, "Specify a baseUrl for relative revalidation URLs.")
    }
  }
  const status = bfcache?.responseStatus
  const responseStatus = typeof status === "number" && Number.isInteger(status) && status >= 200 && status <= 599 ? status : undefined
  if (status !== undefined && responseStatus === undefined) errors.set(BFCACHE, "responseStatus must be an HTTP final response status.")
  return {
    base,
    activation: {
      durationMs,
      gate,
      inputs: inputs ?? [],
      inputsDeclared: inputs !== undefined,
      entries: new Set(entries),
      timerSlackMs,
      networkDelayMs,
      apiCompletionDelayMs,
      fullscreenAllowed: boolean(activation?.fullscreenAllowed),
      pickerRendered: boolean(activation?.pickerRendered),
      pickerSameOrigin: boolean(activation?.pickerSameOrigin),
      paymentSupported: activation?.paymentSupported === true,
    },
    supportsTypes: boolean(trusted?.trustedTypesSupported),
    enforcedCsp,
    reportOnlyCsp,
    noDefaultPolicy: boolean(trusted?.noDefaultPolicy),
    sandboxLayers,
    nestedDocument: sandbox?.nestedDocument === true,
    requireOpaqueFrameOrigin: sandbox?.requireOpaqueFrameOrigin === true,
    requireBlockedFrameScripts: sandbox?.requireBlockedFrameScripts === true,
    requireNoOpener: sandbox?.requireNoOpener === true,
    popupSeparatesGroup: boolean(sandbox?.popupSeparatesGroup),
    cookie: cookieContext,
    responseEntries: new Set(strings(cookie?.responseEntries)),
    responseTopNavigation: cookie?.responseTopNavigation === true,
    exposure: exposure === "isolated" || exposure === "always" || exposure === "unavailable" ? exposure : undefined,
    isolation: isolationOf(cookie),
    bfcache: {
      unloadBlocks: boolean(bfcache?.unloadBlocksBfcache),
      restore: bfcache?.restore === true,
      restoreDeclared: typeof bfcache?.restore === "boolean",
      socketNeedsReconnect: boolean(bfcache?.socketNeedsReconnect),
      socketStateOnRestore: bfcache?.socketStateOnRestore === "stale-open" ? "stale-open" : "closed",
      socketsBlock: boolean(bfcache?.webSocketBlocksBfcache),
      endpoints,
      responseStatus,
      awayMs: milliseconds(bfcache?.awayMs),
    },
    errors,
  }
}
