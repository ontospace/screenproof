import { describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { findRuleById } from "../src/bin/catalog"
import { scanProjectFiles } from "../src/bin/fs-scan"
import { verifyCrossOrigin } from "../src/verify/cross-origin/index"
import { verifyResourceTypestate } from "../src/verify/deep/systems/resource-typestate"
import { REACT_CODE_TO_RULE } from "../src/verify/formal-cues"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifyProject } from "../src/verify/runner"

describe("FP-3 regressions", () => {
  test("fs-scan and parse-error runner both skip minified public JS bundles while scanning normal app code", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-fp3-scan-"))
    try {
      mkdirSync(join(dir, "web/public/codec"), { recursive: true })
      mkdirSync(join(dir, "src"), { recursive: true })
      const minified = `var Module = function(){}\n${"a=1;".repeat(200)}if(bad syntax\n`
      writeFileSync(join(dir, "web/public/codec/encoder.js"), minified)
      writeFileSync(join(dir, "src/app.ts"), "export const ok = 1\n")

      const scanned = scanProjectFiles(dir)
      expect(scanned.files).toContain("src/app.ts")
      expect(scanned.files.some((f) => f.includes("encoder.js"))).toBe(false)

      const rep = await verifyProject({ dir, noCache: true, skipSmt: true })
      expect(rep.receipt.findings.filter((f) => f.code === "core/parse-error")).toEqual([])
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })

  test("proto-clobber handles .ts imports, typed arrays, inline/destructured props, numeric unions, 2D arrays, and disjoint concat helpers", async () => {
    const res = await verifyProtoClobber(
      [
        {
          path: "src/keys.ts",
          code: `
            export const NAME_KEY = "harnessName"
            export const envKey = (suffix: string) => "APP_" + suffix
            export class Batch {
              data: Float32Array
              count = 0
              constructor() { this.data = new Float32Array(16) }
              next(): number { return this.count++ }
            }
          `,
        },
        {
          path: "src/use.ts",
          code: `
            import { NAME_KEY, envKey, Batch } from "./keys.ts"
            const AXES: readonly { side: number; limit: number }[] = [{ side: 0, limit: -1 }]
            export const writeAll = (
              meta: Record<string, unknown>,
              env: Record<string, string | undefined>,
              at: readonly number[],
              state: { cameFrom: Int32Array; gScore: Float32Array },
              box: Float64Array,
              grid: { ch: string }[][],
              flag: boolean,
              idx: 0 | 1,
              arr: number[],
              n: number,
            ) => {
              meta[NAME_KEY] = "ok"
              env[envKey("API_TOKEN")] = "x"
              const key = flag ? "alpha" : "beta"
              meta[key] = 1
              arr[idx] = 2
              const list = flag ? (box.slice() as Uint32Array) : Uint32Array.from({ length: n }, (_, i) => i)
              for (const i of at) list[i + 1] = list[i]!
              for (const { side, limit } of AXES) box[side] = limit
              const row = grid[0]!
              row[idx] = { ch: "a" }
              state.cameFrom[idx] = 1
              state.gScore[idx] = 2
              const b = new Batch()
              const o = b.next()
              b.data[o + 1] = 3
            }
            export const Cards = ({ refs, offset }: { refs: { current: Array<HTMLButtonElement | null> }; offset: number }) =>
              [0, 1].map((_, k) => { refs.current[k + offset] = null })
          `,
        },
      ],
      { skipSmt: true }
    )
    expect(res.findings).toEqual([])

    const unsafe = await verifyProtoClobber(
      [{ path: "src/bad.ts", code: `export const set = (obj: Record<string, unknown>, userKey: string) => { obj[userKey] = { polluted: true } }` }],
      {
        skipSmt: true,
      }
    )
    expect(unsafe.findings.some((f) => f.code === "unguarded-proto-write")).toBe(true)
  })

  test("resource-typestate distinguishes Web Audio createBuffer from WebGPU and tracks MediaStreamTrack ownership return", async () => {
    const audio = await verifyResourceTypestate({
      fileName: "audio.ts",
      source: `
        export function makeSilent(ctx: AudioContext) {
          const buffer = ctx.createBuffer(1, 256, ctx.sampleRate)
          return buffer.length
        }
      `,
    })
    expect(audio.findings).toEqual([])

    const gpu = await verifyResourceTypestate({
      fileName: "gpu.ts",
      source: `
        export async function leak(device: GPUDevice, send: (b: GPUBuffer) => Promise<void>) {
          const buf = device.createBuffer({ size: 64, usage: 1 })
          await send(buf)
          buf.destroy()
        }
      `,
    })
    expect(gpu.findings.some((f) => f.code === "resource-leak-throw-path")).toBe(true)

    const mic = await verifyResourceTypestate({
      fileName: "mic.ts",
      source: `
        export async function captureMic(): Promise<MediaStreamTrack> {
          const stream = await navigator.mediaDevices.getUserMedia({ audio: true })
          const track = stream.getAudioTracks()[0]
          for (const other of stream.getTracks()) {
            if (other !== track) other.stop()
          }
          if (!track) throw new Error("missing")
          return track
        }
      `,
    })
    expect(mic.findings).toEqual([])
  })

  test("cross-origin allows dedicated Worker globalThis.postMessage while still flagging window/contentWindow", async () => {
    const worker = await verifyCrossOrigin(
      [
        {
          path: "src/analyzer.ts",
          code: `
            globalThis.onmessage = (ev: MessageEvent) => {
              const reply = { ok: true, id: ev.data }
              globalThis.postMessage(reply)
            }
          `,
        },
      ],
      { allowedOrigins: ["https://app.example"] }
    )
    expect(worker.findings).toEqual([])
    expect(worker.ignoredNonWindowCalls).toHaveLength(1)

    const win = await verifyCrossOrigin([{ path: "src/ui.ts", code: `export const ping = (f: HTMLIFrameElement) => { f.contentWindow.postMessage("hi") }` }], {
      allowedOrigins: ["https://app.example"],
    })
    expect(win.findings.some((f) => f.code === "unvalidated-target-origin")).toBe(true)
  })

  test("formal-cues maps unstable-list-key to react/unstable-list-key instead of react/provider-key-composition", () => {
    expect(REACT_CODE_TO_RULE["unstable-list-key"]).toBe("react/unstable-list-key")
    expect(REACT_CODE_TO_RULE["missing-context-provider"]).toBe("react/provider-key-composition")
    expect(findRuleById("react/unstable-list-key")).toBeDefined()
  })
})
