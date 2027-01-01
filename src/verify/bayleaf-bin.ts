// Native Bayleaf binary discovery, version probing, and Node-22-safe @ontoapp/bayleaf WASM loader.
import { spawnSync } from "node:child_process"
import { readFileSync } from "node:fs"
import { createRequire } from "node:module"
import { homedir } from "node:os"
import { dirname, join, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import { getBayleafNodeVersionTag, isBayleafNodeReadySync } from "./bayleaf-node"
import { findExecutableOnPath, isExecutable } from "./smt"

export interface BayleafWasmGlue {
  readonly version: () => string
  readonly compile_to_vcs_session_parts: (source: string, filename: string, timeoutSecs: number, memberPrefixesCsv: string, onPart: (partJson: string) => void) => string
  readonly compile_project_to_vcs_session_parts: (filesJson: string, filename: string, optionsJson: string, onPart: (partJson: string) => void) => string
  readonly format_counterexample: (modelSmt2: string) => string
  readonly finalize_report: (filename: string, verdictsTsv: string) => string
  readonly __wbg_set_wasm: (exports: WebAssembly.Exports) => void
}

let cachedNativePath: string | null | undefined
let cachedNativeVersion: string | undefined
let cachedWasm: BayleafWasmGlue | null | undefined
let cachedWasmPromise: Promise<BayleafWasmGlue | undefined> | undefined

const BAYLEAF_TARGET_MAP: Readonly<Record<string, string>> = {
  "darwin-arm64": "aarch64-apple-darwin",
  "darwin-x64": "x86_64-apple-darwin",
  "linux-x64": "x86_64-unknown-linux-gnu",
  "linux-arm64": "aarch64-unknown-linux-gnu",
}

const resolveBundledBayleafInfo = (): { readonly version?: string; readonly wrapperPath?: string } => {
  try {
    const req = createRequire(import.meta.url)
    const pkgPath = resolve(dirname(req.resolve("@ontoapp/bayleaf/node")), "..", "package.json")
    const pkg = JSON.parse(readFileSync(pkgPath, "utf8")) as { readonly version?: string }
    const wrapper = join(dirname(pkgPath), "bin", "bayleaf.mjs")
    return {
      ...(typeof pkg.version === "string" ? { version: pkg.version } : {}),
      ...(isExecutable(wrapper) ? { wrapperPath: wrapper } : {}),
    }
  } catch {
    return {}
  }
}

const findCachedBayleafNative = (version: string | undefined): string | undefined => {
  if (version === undefined) return undefined
  const target = BAYLEAF_TARGET_MAP[`${process.platform}-${process.arch}`]
  if (target === undefined) return undefined
  const cacheOverride = process.env.BAYLEAF_CACHE_DIR?.trim()
  const xdg = process.env.XDG_CACHE_HOME?.trim()
  const root = cacheOverride ? resolve(cacheOverride) : join(xdg || join(homedir(), ".cache"), "bayleaf")
  const candidate = join(root, `v${version}`, target, "bayleaf")
  return isExecutable(candidate) ? candidate : undefined
}

/** Resolve the native `bayleaf` executable (or bundled `@ontoapp/bayleaf/bin/bayleaf.mjs` wrapper) path. */
export const findBayleafBinary = (explicit?: string): string | undefined => {
  if (explicit !== undefined && explicit.length > 0) return isExecutable(explicit) ? explicit : undefined
  const envPath = process.env.BAYLEAF_PATH
  if (envPath !== undefined && envPath.length > 0) return isExecutable(envPath) ? envPath : undefined
  if (cachedNativePath !== undefined) return cachedNativePath ?? undefined
  const bundled = resolveBundledBayleafInfo()
  const cachedBin = findCachedBayleafNative(bundled.version)
  if (cachedBin !== undefined) {
    cachedNativePath = cachedBin
    return cachedBin
  }
  const hit = findExecutableOnPath("bayleaf")
  if (hit && hit.length > 0) {
    cachedNativePath = hit
    return hit
  }
  if (process.env.BAYLEAF_MODE !== "wasm" && bundled.wrapperPath !== undefined) {
    cachedNativePath = bundled.wrapperPath
    return bundled.wrapperPath
  }
  cachedNativePath = null
  return undefined
}

/** Return the installed native `bayleaf` version string, or `"unavailable"`. */
export const getBayleafVersion = (explicitPath?: string): string => {
  if ((explicitPath === undefined || explicitPath.length === 0) && !(process.env.BAYLEAF_PATH && process.env.BAYLEAF_PATH.length > 0) && isBayleafNodeReadySync()) {
    const nodeTag = getBayleafNodeVersionTag()
    if (nodeTag !== undefined) return nodeTag
  }
  const bin = findBayleafBinary(explicitPath)
  if (bin === undefined) return "unavailable"
  if (explicitPath === undefined && cachedNativeVersion !== undefined) return cachedNativeVersion
  const res = bin.endsWith(".mjs")
    ? spawnSync(process.execPath, [bin, "--version"], { encoding: "utf8", timeout: 3000 })
    : spawnSync(bin, ["--version"], { encoding: "utf8", timeout: 3000 })
  const ver = res.status === 0 ? `bayleaf-native-${res.stdout.trim()}` : "bayleaf-native-unknown"
  if (explicitPath === undefined) cachedNativeVersion = ver
  return ver
}

const initBayleafWasm = async (): Promise<BayleafWasmGlue | undefined> => {
  try {
    const req = createRequire(import.meta.url)
    const wasmDir = dirname(req.resolve("@ontoapp/bayleaf"))
    const wasmBytes = readFileSync(join(wasmDir, "pkg/bayleaf_wasm_bg.wasm"))
    const glue = (await import(pathToFileURL(join(wasmDir, "pkg/bayleaf_wasm_bg.js")).href)) as BayleafWasmGlue
    const inst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), { "./bayleaf_wasm_bg.js": glue as unknown as WebAssembly.ModuleImports })
    glue.__wbg_set_wasm(inst.exports)
    if (typeof inst.exports.__wbindgen_start === "function") (inst.exports.__wbindgen_start as () => void)()
    cachedWasm = glue
    return glue
  } catch {
    cachedWasm = null
    return undefined
  }
}

/** Load `@ontoapp/bayleaf` WASM using Node-22-safe `createRequire` + `readFileSync` + `WebAssembly.Module`. */
export const loadBayleafWasm = async (): Promise<BayleafWasmGlue | undefined> => {
  if (cachedWasm !== undefined) return cachedWasm ?? undefined
  if (cachedWasmPromise === undefined) {
    cachedWasmPromise = initBayleafWasm().finally(() => {
      cachedWasmPromise = undefined
    })
  }
  return cachedWasmPromise
}

/** Format a raw Z3 `(get-model)` string using Bayleaf's formatter when WASM is available, else fallback cleanup. */
export const formatCounterexample = async (modelSmt2: string): Promise<string> => {
  const trimmed = modelSmt2.trim()
  if (trimmed.length === 0) return ""
  const wasm = await loadBayleafWasm()
  if (wasm !== undefined) {
    try {
      const parsed = JSON.parse(wasm.format_counterexample(trimmed)) as { readonly raw?: string }
      if (parsed.raw && parsed.raw.trim().length > 0) return parsed.raw.trim()
    } catch {
      /* fall back to raw model */
    }
  }
  return trimmed
}
