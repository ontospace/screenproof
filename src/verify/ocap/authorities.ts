import { type CapabilityKind } from "./index"

export const GLOBAL_AUTHORITIES: Readonly<Record<string, CapabilityKind>> = {
  fetch: "network",
  XMLHttpRequest: "network",
  WebSocket: "network",
  EventSource: "network",
  sendBeacon: "network",
  localStorage: "storage",
  sessionStorage: "storage",
  indexedDB: "storage",
  eval: "code-exec",
  Function: "code-exec",
  open: "navigation",
  cookie: "cookies",
  clipboard: "clipboard",
  geolocation: "geolocation",
  subtle: "crypto",
  env: "env",
}

export const MODULE_AUTHORITIES: Readonly<Record<string, CapabilityKind>> = {
  fs: "fs",
  "node:fs": "fs",
  "fs/promises": "fs",
  "node:fs/promises": "fs",
  child_process: "process",
  "node:child_process": "process",
  process: "process",
  "node:process": "process",
  worker_threads: "process",
  "node:worker_threads": "process",
  vm: "code-exec",
  "node:vm": "code-exec",
  net: "network",
  "node:net": "network",
  http: "network",
  "node:http": "network",
  https: "network",
  "node:https": "network",
  tls: "network",
  "node:tls": "network",
  dns: "network",
  "node:dns": "network",
  "dns/promises": "network",
  "node:dns/promises": "network",
  dgram: "network",
  "node:dgram": "network",
}

export const CHAINED_AMBIENT_PROPS: Readonly<Record<string, ReadonlySet<string>>> = {
  document: new Set(["cookie"]),
  navigator: new Set(["sendBeacon", "clipboard", "geolocation"]),
  process: new Set(["env"]),
  crypto: new Set(["subtle"]),
}

export const isChainedAmbientProp = (recv: string, prop: string): boolean => CHAINED_AMBIENT_PROPS[recv]?.has(prop) === true

export const GLOBAL_ROOTS = new Set(["globalThis", "window", "self", "global"])
