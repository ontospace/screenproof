import type { Node } from "../../lang/ts"
import type { Execution } from "./execute"
import { allocate, attachIssue, branch, opaque, scalar, sourceSite, valueConstant, type Branch, type RenderState, type Value } from "./render-ir"
import { jsString, objectFields } from "./render-values"
import { intToNumber, literal, op, representedInteger, type Origin, type Scalar, type Term } from "./terms"
import { computeDigest } from "../../receipt"

const sampleLocales = ["en-US", "de-DE", "ar-EG"]
const sampleZones = ["UTC", "America/Los_Angeles", "Asia/Kolkata"]
const dateRange = 8_640_000_000_000_000

const indexOfExecution = (state: RenderState): string => `${state.invocations}/${state.allocation}`
const originAt = (node: Node, kind: Origin["kind"], label: string): Origin => ({ ...sourceSite(node), kind, label })

const clock = (ex: Execution, state: RenderState, at: Node, kind: "Date.now" | "performance.now"): Branch<Term> => {
  const reference = allocate(ex.ctx, state, at)
  const origin = originAt(at, "clock", kind)
  const label = `${kind}@${origin.key}#${indexOfExecution(reference.state)}`
  const options = { world: ex.ctx.world, origin, range: kind === "Date.now" ? ([-dateRange, dateRange] as const) : ([0, dateRange] as const) }
  const variable = ex.ctx.terms.variable(kind === "Date.now" ? "Int" : "Float64", label, options)
  return branch(reference.state, kind === "Date.now" ? intToNumber(variable) : variable)
}

const random = (ex: Execution, state: RenderState, at: Node, kind: "Math.random" | "crypto.randomUUID"): Branch<Value> => {
  const reference = allocate(ex.ctx, state, at)
  const origin = originAt(at, "random", kind)
  const label = `${kind}@${origin.key}#${indexOfExecution(reference.state)}`
  const options = { world: ex.ctx.world, origin }
  if (kind === "Math.random") {
    return branch(reference.state, scalar(ex.ctx.terms.variable("Float64", label, { ...options, range: [0, 1 - 2 ** -53] })))
  }
  const samples = ["00000000-0000-4000-8000-000000000000", "ffffffff-ffff-4fff-bfff-ffffffffffff"]
  return branch(
    reference.state,
    scalar(
      ex.ctx.terms.variable("String", label, {
        ...options,
        samples,
        accepts: (v) => typeof v === "string" && /^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/.test(v),
      })
    )
  )
}

const directDate = (ex: Execution, state: RenderState, at: Node, args: readonly Value[]): Branch<Value> => {
  const identity = allocate(ex.ctx, state, at)
  if (!args.length) {
    const reading = clock(ex, identity.state, at, "Date.now")
    return branch(reading.state, { tag: "date", ref: identity.value, time: reading.value })
  }
  if (args.length !== 1) return branch(state, opaque(at, "Multi-argument Date construction depends on local calendar conversion."))
  const value = args[0]!
  if (value.tag === "date") return branch(identity.state, { ...value, ref: identity.value })
  const constant = valueConstant(value)
  if (typeof constant === "string" && /^\d{4}-\d\d-\d\dT\d\d:\d\d(?::\d\d(?:\.\d+)?)?(?:Z|[+-]\d\d:\d\d)$/.test(constant)) {
    return branch(identity.state, { tag: "date", ref: identity.value, time: literal(new Date(constant).getTime()) })
  }
  if (value.tag === "scalar" && value.term.sort === "Float64") {
    return branch(identity.state, { tag: "date", ref: identity.value, time: op("Float64", "uf_date_clip", (v) => new Date(v as number).getTime(), value.term) })
  }
  return branch(state, opaque(at, "Date input requires a numeric timestamp or an ISO timestamp with explicit offset."))
}

const constant = (state: RenderState, input: Value | undefined): unknown => {
  if (input === undefined || input.tag === "undefined") return undefined
  if (input.tag === "array") return input.items.map((v) => constant(state, v))
  if (input.tag === "null") return null
  if (input.tag === "object" && !input.input) return Object.fromEntries([...objectFields(state, input)].map(([name, value]) => [name, constant(state, value)]))
  const value = valueConstant(input)
  if (value === undefined) throw new Error("Dynamic Intl option.")
  return value
}

const formatting = (ex: Execution, state: RenderState, kind: "date" | "number", method: string, input: Value, args: readonly Value[], at: Node): Branch<Value> => {
  const value = input.tag === "date" ? input.time : input.tag === "scalar" && input.term.sort === "Float64" ? input.term : undefined
  if (!value) return branch(state, opaque(at, "Locale formatting needs a modeled Date or number."))
  const inputTerm = representedInteger(value) ?? value
  const origin = originAt(at, "locale", method)
  try {
    const locales = constant(state, args[0]) as string | string[] | undefined
    const options = constant(state, args[1]) as (Intl.DateTimeFormatOptions & Intl.NumberFormatOptions) | undefined
    if (args.length > 2) return branch(state, opaque(at, "Unsupported arguments to locale formatting."))
    const envLocale =
      locales === undefined || (Array.isArray(locales) && locales.length === 0)
        ? ex.ctx.terms.variable("String", "locale", { world: ex.ctx.world, origin, samples: sampleLocales })
        : literal("")
    const envZone =
      kind === "date" && options?.timeZone === undefined ? ex.ctx.terms.variable("String", "timeZone", { world: ex.ctx.world, origin, samples: sampleZones }) : literal("")
    const format = (timestamp: Scalar, local: Scalar, zone: Scalar): string => {
      const locale = local === "" ? locales : (local as string)
      if (kind === "number") return new Intl.NumberFormat(locale, options).format(Number(timestamp))
      const pinned = zone === "" ? options : { ...options, timeZone: zone as string }
      const date = new Date(Number(timestamp))
      if (method === "toLocaleDateString") return date.toLocaleDateString(locale, pinned)
      if (method === "toLocaleTimeString") return date.toLocaleTimeString(locale, pinned)
      if (method === "toLocaleString") return date.toLocaleString(locale, pinned)
      return new Intl.DateTimeFormat(locale, pinned).format(date)
    }
    const signature = computeDigest(JSON.stringify([kind, method, locales, options, inputTerm.sort])).slice(0, 20)
    return branch(state, scalar(op("String", `uf_format_${signature}`, format, inputTerm, envLocale, envZone)))
  } catch {
    return branch(state, opaque(at, "Invalid or dynamic Intl options cannot be replayed."))
  }
}

export const evaluateEnvironment = (ex: Execution, state: RenderState, name: string, receiver: Value | undefined, args: readonly Value[], at: Node): Branch<Value> | undefined => {
  if (name === "Date.now" || name === "performance.now") {
    const reading = clock(ex, state, at, name)
    return branch(reading.state, scalar(reading.value))
  }
  if (name === "Math.random" || name === "crypto.randomUUID") return random(ex, state, at, name)
  if (name === "new Date") return directDate(ex, state, at, args)
  if (name === "new Intl.DateTimeFormat" || name === "Intl.DateTimeFormat" || name === "new Intl.NumberFormat" || name === "Intl.NumberFormat") {
    const identity = allocate(ex.ctx, state, at)
    return branch(identity.state, { tag: "formatter", type: name.endsWith("DateTimeFormat") ? "date" : "number", ref: identity.value, args })
  }
  if (name === "formatter.format" && receiver?.tag === "formatter" && args[0]) return formatting(ex, state, receiver.type, "format", args[0], receiver.args, at)
  if (receiver?.tag === "date") {
    if (name === "date.getTime" || name === "date.valueOf") return branch(state, scalar(receiver.time))
    if (name === "date.toUTCString") {
      const time = receiver.time
      return branch(state, scalar(op("String", `uf_date_utc_${time.sort}`, (v) => new Date(Number(v)).toUTCString(), time)))
    }
    if (name === "date.toISOString") {
      if (receiver.time.kind === "constant" && Number.isNaN(receiver.time.value))
        return branch(state, { tag: "error", site: sourceSite(at), message: "Cannot serialize an invalid date as ISO." })
      if (receiver.time.kind === "operation" && receiver.time.code === "uf_date_clip")
        return branch(state, opaque(at, "A dynamic Date timestamp can be invalid during ISO serialization."))
      const time = representedInteger(receiver.time) ?? receiver.time
      return branch(state, scalar(op("String", `uf_date_iso_${time.sort}`, (v) => new Date(Number(v)).toISOString(), time)))
    }
    if (name === "date.toLocaleString" || name === "date.toLocaleDateString" || name === "date.toLocaleTimeString") {
      return formatting(ex, state, "date", name.slice(5), receiver, args, at)
    }
    if (name === "date.getTimezoneOffset") {
      const origin = originAt(at, "locale", "getTimezoneOffset")
      const tz = ex.ctx.terms.variable("String", "timeZone", { world: ex.ctx.world, origin, samples: sampleZones })
      return branch(
        state,
        scalar(
          op(
            "Float64",
            "uf_date_offset",
            (value, zone) => {
              // UTC and explicit offsets provide representative replay environments.
              const z = new Intl.DateTimeFormat("en-US", { timeZone: zone as string, timeZoneName: "longOffset" })
                .formatToParts(new Date(value as number))
                .find((part) => part.type === "timeZoneName")?.value
              if (z === "GMT") return 0
              const match = /^GMT([+-])(\d\d):(\d\d)$/.exec(z ?? "")
              if (!match) return NaN
              return (Number(match[2]) * 60 + Number(match[3])) * (match[1] === "+" ? -1 : 1)
            },
            receiver.time,
            tz
          )
        )
      )
    }
  }
  if (name === "scalar.toLocaleString" && receiver?.tag === "scalar") {
    if (receiver.term.sort === "Float64") return formatting(ex, state, "number", "toLocaleString", receiver, args, at)
    const text = jsString(receiver)
    return text ? branch(state, scalar(text)) : undefined
  }
  if (name === "crypto.getRandomValues") {
    return branch(
      attachIssue(state, sourceSite(at), "crypto.getRandomValues mutates a typed-array backing buffer."),
      opaque(at, "Typed-array cryptographic randomness has no render replay model.")
    )
  }
  return undefined
}
