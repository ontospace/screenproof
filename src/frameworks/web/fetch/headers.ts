import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { RecordValue, type Value } from "../nav/values"
import type { FetchHost } from "./host"
import type { Member } from "./model"

export class HeaderValue extends RecordValue {
  constructor(
    readonly values: Headers,
    readonly guard: "none" | "request" | "request-no-cors" | "response" | "immutable" = "none"
  ) {
    super("Headers")
  }
}

const forbidden = new Set([
  "accept-charset",
  "accept-encoding",
  "access-control-request-headers",
  "access-control-request-method",
  "connection",
  "content-length",
  "cookie",
  "cookie2",
  "date",
  "dnt",
  "expect",
  "host",
  "keep-alive",
  "origin",
  "referer",
  "set-cookie",
  "te",
  "trailer",
  "transfer-encoding",
  "upgrade",
  "via",
])
export const forbiddenRequest = (name: string): boolean => forbidden.has(name) || name.startsWith("sec-") || name.startsWith("proxy-")
const allowedContentType = new Set(["application/x-www-form-urlencoded", "multipart/form-data", "text/plain"])
const unsafe = (value: string): boolean =>
  [...value].some((ch) => {
    const code = ch.charCodeAt(0)
    return (code < 32 && code !== 9) || code === 127 || '"():<>?@[\\]{}'.includes(ch)
  })
const digits = (value: string): boolean => value.length > 0 && [...value].every((ch) => ch >= "0" && ch <= "9")
const simpleRange = (value: string): boolean => {
  if (!value.startsWith("bytes=")) return false
  const [first, last, more] = value.slice(6).split("-")
  return first !== undefined && last !== undefined && more === undefined && digits(first) && (last === "" || (digits(last) && BigInt(first) <= BigInt(last)))
}
export const simpleHeader = (key: string, value: string): boolean => {
  if (value.length > 128) return false
  if (key === "accept") return !unsafe(value)
  if (key === "range") return simpleRange(value)
  if (key === "content-type") return !unsafe(value) && allowedContentType.has(value.split(";")[0]!.trim().toLowerCase())
  if (key === "accept-language" || key === "content-language") return [...value].every((ch) => "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz *,-.;=".includes(ch))
  return false
}

export const createHeaders = (host: FetchHost, input: Value, node: Node, guard: HeaderValue["guard"] = "none"): HeaderValue => {
  const native = new globalThis.Headers()
  const initial =
    input instanceof HeaderValue ? [...input.values] : input instanceof RecordValue ? [...input.fields] : Array.isArray(input) ? input : input === undefined ? [] : null
  if (initial === null) throw new Boundary("The HeadersInit list or record is unavailable.", node)
  try {
    for (const pair of initial) {
      if (!Array.isArray(pair) || pair.length !== 2) throw runtimeThrow("TypeError")
      const key = host.string(pair[0], node).toLowerCase()
      const value = host.string(pair[1], node)
      if (guard === "request" && forbiddenRequest(key)) continue
      if (guard === "request-no-cors" && (forbiddenRequest(key) || !simpleHeader(key, value))) continue
      if (guard === "response" && (key === "set-cookie" || key === "set-cookie2")) continue
      native.append(key, value)
    }
  } catch (error) {
    if (error instanceof TypeError) throw runtimeThrow("TypeError")
    throw error
  }
  return new HeaderValue(native, guard)
}

export const headersMember = (host: FetchHost, receiver: Value, key: string): Member => {
  if (!(receiver instanceof HeaderValue) || !["get", "has", "set", "append", "delete"].includes(key)) return undefined
  return {
    value: host.method(receiver, key, async ([name, value], node) => {
      const header = host.string(name, node).toLowerCase()
      try {
        if (key === "get") return receiver.values.get(header)
        if (key === "has") return receiver.values.has(header)
        if (receiver.guard === "immutable") throw runtimeThrow("TypeError")
        if ((receiver.guard === "request" || receiver.guard === "request-no-cors") && forbiddenRequest(header)) return undefined
        if (receiver.guard === "response" && (header === "set-cookie" || header === "set-cookie2")) return undefined
        if (receiver.guard === "request-no-cors") {
          const combined = key === "append" && receiver.values.has(header) ? receiver.values.get(header) + ", " + host.string(value, node) : host.string(value ?? "", node)
          if (!simpleHeader(header, combined)) return undefined
        }
        if (key === "delete") receiver.values.delete(header)
        else if (key === "append") receiver.values.append(header, host.string(value, node))
        else receiver.values.set(header, host.string(value, node))
        return undefined
      } catch (error) {
        if (error instanceof TypeError) throw runtimeThrow("TypeError")
        throw error
      }
    }),
  }
}
