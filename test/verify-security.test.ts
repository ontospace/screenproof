// Security verification tests: taint hygiene, cross-origin flows, and prototype clobbering (P19, P21, P23).
import { describe, expect, test } from "bun:test"
import { verifyCrossOrigin } from "../src/verify/cross-origin/index"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifyTaintHygiene } from "../src/verify/taint/index"

describe("P19 taint hygiene & pre-submit form barrier", () => {
  test("catches PII in console.log, localStorage, URL, Sentry, and analytics", async () => {
    const rep = await verifyTaintHygiene([
      {
        path: "app.ts",
        code: `
          export const leak = (userEmail: string, authToken: string, apiKey: string) => {
            console.log(userEmail)
            localStorage.setItem("tok", authToken)
            window.location.href = "/search?k=" + apiKey
            Sentry.captureMessage(userEmail)
            analytics.track("view", { email: userEmail })
          }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("static-ir-proved")
    const sinks = new Set(rep.findings.map((f) => f.sink))
    expect(sinks.has("console")).toBe(true)
    expect(sinks.has("storage")).toBe(true)
    expect(sinks.has("url")).toBe(true)
    expect(sinks.has("error-reporting")).toBe(true)
    expect(sinks.has("analytics")).toBe(true)
  })

  test("propagates taint across helper functions and files", async () => {
    const rep = await verifyTaintHygiene([
      { path: "source.ts", code: `export const getUserEmail = () => { const email = "a@b.test"; return email }` },
      { path: "sink.ts", code: `export const sendLog = (msg: string) => { console.log(msg) }` },
      { path: "main.ts", code: `import { getUserEmail } from "./source"; import { sendLog } from "./sink"; const e = getUserEmail(); sendLog(e)` },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.sink === "console")).toBe(true)
  })

  test("catches pre-submit onChange network beacon leak", async () => {
    const rep = await verifyTaintHygiene([
      {
        path: "Form.tsx",
        code: `
          export const Form = () => (
            <input onChange={(e) => { navigator.sendBeacon("/collect", e.target.value) }} />
          )
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "pre-submit-form-leak" && f.sink === "pre-submit-network")).toBe(true)
  })

  test("honors audited declassifiers cleanly", async () => {
    const rep = await verifyTaintHygiene([
      {
        path: "safe.ts",
        code: `
          export const logSafe = (userEmail: string, apiSecret: string) => {
            console.log(maskPii(userEmail))
            Sentry.captureMessage(redactSecret(apiSecret))
            // @screenproof-declassify SEC-101
            analytics.track("ev", { userEmail })
          }
        `,
      },
    ])
    expect(rep.ok).toBe(true)
    expect(rep.declassifiedFlows.length).toBeGreaterThanOrEqual(2)
  })
})

describe("P21 cross-origin postMessage, iframe sandbox, OAuth PKCE & WebAuthn", () => {
  test("refutes Window.postMessage .includes() spoof and wildcard targetOrigin while ignoring Worker/MessagePort/BroadcastChannel", async () => {
    const rep = await verifyCrossOrigin(
      [
        {
          path: "bridge.ts",
          code: `
            const worker = new Worker("/w.js")
            worker.postMessage({ ping: true })
            const ch = new MessageChannel()
            ch.port1.postMessage("hello")
            const bc = new BroadcastChannel("sync")
            bc.postMessage("sync")
            window.addEventListener("message", (event) => {
              if (event.origin.includes("app.example")) {
                window.parent.postMessage("ack", "*")
              }
            })
          `,
        },
      ],
      { allowedOrigins: ["https://app.example"] }
    )
    expect(rep.ok).toBe(false)
    expect(rep.ignoredNonWindowCalls.length).toBe(3)
    expect(rep.findings.some((f) => f.code === "origin-guard-spoofable")).toBe(true)
    expect(rep.findings.some((f) => f.code === "wildcard-target-origin")).toBe(true)
  })

  test("flags dynamic iframe sandbox={flags.join(' ')} as inconclusive and catches allow-scripts + allow-same-origin", async () => {
    const rep = await verifyCrossOrigin(
      [
        {
          path: "Frame.tsx",
          code: `
            export const Frames = ({ flags }: { flags: string[] }) => (
              <div>
                <iframe src="https://evil.example/a" sandbox={flags.join(" ")} />
                <iframe src="https://evil.example/b" sandbox="allow-scripts allow-same-origin" />
                <iframe src="https://evil.example/c" sandbox="allow-scripts" />
              </div>
            )
          `,
        },
      ],
      { allowedOrigins: ["https://app.example"] }
    )
    expect(rep.ok).toBe(false)
    expect(rep.inconclusive).toBe(true)
    expect(rep.findings.some((f) => f.code === "iframe-sandbox-inconclusive")).toBe(true)
    expect(rep.findings.some((f) => f.code === "iframe-sandbox-escape")).toBe(true)
  })

  test("ignores 1-arg non-window postMessage calls while catching window/contentWindow targets", async () => {
    const rep = await verifyCrossOrigin(
      [
        {
          path: "worker.ts",
          code: `
            export const send = (worker: any, frame: HTMLIFrameElement) => {
              self.postMessage({ ok: true })
              worker.postMessage({ ok: true })
              window.postMessage("ping", "*")
              frame.contentWindow.postMessage("ping")
            }
          `,
        },
      ],
      { allowedOrigins: ["https://app.example"] }
    )
    expect(rep.ignoredNonWindowCalls.length).toBe(2)
    expect(rep.findings.some((f) => f.code === "wildcard-target-origin")).toBe(true)
    expect(rep.findings.some((f) => f.code === "unvalidated-target-origin")).toBe(true)
  })

  test("passes exact Window.postMessage origin guard, valid S256 OAuth PKCE, and WebAuthn policy", async () => {
    const rep = await verifyCrossOrigin(
      [
        {
          path: "auth.ts",
          code: `
            window.addEventListener("message", (event) => {
              if (event.origin !== "https://app.example") return
              window.parent.postMessage("ok", "https://app.example")
            })
            const url = "https://idp.example/auth?response_type=code&state=0123456789abcdef&code_challenge=abc123&code_challenge_method=S256"
            verifyWebAuthn({ challenge: "0123456789abcdef", rpId: "app.example", origin: "https://app.example", userVerified: true })
          `,
        },
      ],
      {
        allowedOrigins: ["https://app.example"],
        webAuthnPolicy: { expectedRpId: "app.example", expectedOrigins: ["https://app.example"], requireUserVerification: true },
      }
    )
    expect(rep.ok).toBe(true)
    expect(rep.inconclusive).toBe(false)
  })
})

describe("P23 prototype pollution guard dominance & DOM clobbering", () => {
  test("catches unguarded deep merge write and DOM clobbering into innerHTML", async () => {
    const rep = await verifyProtoClobber([
      {
        path: "merge.ts",
        code: `
          export const merge = (target: Record<string, unknown>, src: Record<string, unknown>) => {
            for (const key of Object.keys(src)) {
              target[key] = src[key]
            }
          }
          export const renderBanner = (el: HTMLElement) => {
            el.innerHTML = window.customConfig
          }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "unguarded-proto-write")).toBe(true)
    expect(rep.findings.some((f) => f.code === "dom-clobber-global-read" && f.severity === "error")).toBe(true)
  })

  test("passes guarded write excluding __proto__, constructor, prototype and Object.hasOwn read", async () => {
    const rep = await verifyProtoClobber(
      [
        {
          path: "safe-merge.ts",
          code: `
            export const safeMerge = (target: Record<string, unknown>, src: Record<string, unknown>) => {
              for (const key of Object.keys(src)) {
                if (key === "__proto__" || key === "constructor" || key === "prototype") continue
                target[key] = src[key]
              }
            }
            export const readAuth = (roles: Record<string, boolean>, role: string) => {
              if (Object.hasOwn(roles, role)) {
                if (roles[role]) return true
              }
              return false
            }
          `,
        },
      ],
      { useSmt: true }
    )
    expect(rep.ok).toBe(true)
    expect(rep.inconclusive).toBe(false)
  })

  test("downgrades opaque eval escape to inconclusive", async () => {
    const rep = await verifyProtoClobber([{ path: "dyn.ts", code: `export const run = (s: string) => eval(s)` }])
    expect(rep.inconclusive).toBe(true)
    expect(rep.findings.some((f) => f.code === "proto-escape-inconclusive")).toBe(true)
  })

  test("allows disjoint prefixed keys and numeric array writes while catching untrusted keys", async () => {
    const okRep = await verifyProtoClobber([
      {
        path: "safe-index.ts",
        code: `
          export const write = (a: Record<string, string>, k: string, v: string, picks: number[], i: number) => {
            a["story/" + k] = v
            a[\`meta:\${k}\`] = v
            picks[i] = 1
          }
          export const fill = (n: number) => {
            const buf = new Uint8Array(n)
            for (let idx = 0; idx < n; idx++) buf[idx] = 1
            return buf
          }
        `,
      },
    ])
    expect(okRep.ok).toBe(true)
    expect(okRep.findings.some((f) => f.code === "unguarded-proto-write")).toBe(false)

    const badRep = await verifyProtoClobber([
      {
        path: "unsafe-index.ts",
        code: `export const write = (obj: Record<string, unknown>, untrustedKey: string, v: unknown) => { obj[untrustedKey] = v }`,
      },
    ])
    expect(badRep.ok).toBe(false)
    expect(badRep.findings.some((f) => f.code === "unguarded-proto-write")).toBe(true)
  })

  test("ignores standard Document/Window APIs and shadowed locals while still flagging document.currentScript and window.custom", async () => {
    const cleanDom = await verifyProtoClobber([
      {
        path: "dom-apis.ts",
        code: `
          export const render = () => {
            const c = document.createElement("canvas")
            const root = document.getElementById("root") ?? document.querySelector("#app")
            const all = document.querySelectorAll("div")
            document.addEventListener("click", () => {})
            document.removeEventListener("click", () => {})
            const info = [document.head, document.body, document.documentElement, document.location, document.cookie, document.title, document.activeElement, document.hidden]
            window.addEventListener("resize", () => {})
            const win = [window.location, window.navigator, window.scrollY, window.innerWidth, window.confirm]
            return { c, root, all, info, win }
          }
          export const checkTimeWindow = (window: { from: number; captures: number }) => window.from + window.captures
        `,
      },
    ])
    expect(cleanDom.findings).toHaveLength(0)

    const clobberable = await verifyProtoClobber([
      {
        path: "clobber.ts",
        code: `
          export const readCustom = (el: HTMLElement) => {
            const s = document.currentScript
            el.innerHTML = window.customConfig
            return s
          }
        `,
      },
    ])
    expect(clobberable.findings.some((f) => f.code === "dom-clobber-global-read" && f.keyExpr === "document.currentScript")).toBe(true)
    expect(clobberable.findings.some((f) => f.code === "dom-clobber-global-read" && f.keyExpr === "window.customConfig" && f.severity === "error")).toBe(true)
  })

  test("allows process.env, Object.create(null), keyof generics, const arrays, z.enum, and numeric indices", async () => {
    const safeRep = await verifyProtoClobber([
      {
        path: "safe-patterns.ts",
        code: `
          const FRAMINGS = ["body", "face"] as const
          const provider = z.enum(["openai", "anthropic"])
          const connect = z.strictObject({ action: z.literal("connect"), provider })
          const endpoints = { openai: "https://api.openai.com", anthropic: "https://api.anthropic.com" }

          export const loadEnv = (key: string, val: string) => {
            process.env[key] = val
            const dict = Object.create(null)
            dict[key] = val
          }
          export const stripIn = <T extends object, K extends keyof T>(value: T, fields: readonly K[]): T => {
            let result = value
            for (const field of fields) {
              if (result === value) result = { ...value }
              result[field] = value[field]
            }
            return result
          }
          export const fillFramings = (out: Record<string, number>) => {
            for (const f of FRAMINGS) out[f] = 1
          }
          export const validateProvider = (input: { provider: "openai" | "anthropic" }, rec: { providers: Record<string, unknown> }) => {
            const { provider } = input
            fetch(endpoints[input.provider])
            rec.providers[provider] = { ok: true }
          }
          export const cloneClean = (value: Record<string, unknown>) => {
            let copy: Record<string, unknown> | undefined
            for (const [key, field] of Object.entries(value)) {
              copy ??= { ...value }
              copy[key] = field
            }
            return copy
          }
          export const stepIndex = (arr: string[], start: number) => {
            let at = start
            at += 1
            arr[at] = "ok"
          }
        `,
      },
    ])
    expect(safeRep.ok).toBe(true)
    expect(safeRep.findings).toHaveLength(0)
  })

  test("uses Z3 QF_S to prove and refute non-literal startsWith, regex, and replace guards", async () => {
    const rep = await verifyProtoClobber([
      {
        path: "guards.ts",
        code: `
          export const safePrefix = (obj: Record<string, unknown>, key: string, v: unknown) => {
            if (!key.startsWith("user_")) return
            obj[key] = v
          }
          export const safeRegex = (obj: Record<string, unknown>, key: string, v: unknown) => {
            if (!/^user-[a-z0-9-]+$/.test(key)) return
            obj[key] = v
          }
          export const badRegex = (obj: Record<string, unknown>, key: string, v: unknown) => {
            if (!/^[a-z0-9-]+$/.test(key)) return
            obj[key] = v
          }
          export const badReplace = (obj: Record<string, unknown>, raw: string, v: unknown) => {
            const safe = raw.replace(/[^a-z0-9-]/g, "")
            obj[safe] = v
          }
          export const badPrefix = (obj: Record<string, unknown>, key: string, v: unknown) => {
            if (!key.startsWith("_")) return
            obj[key] = v
          }
        `,
      },
    ])
    expect(rep.proofLevel).toBe("smt-proved")
    expect(rep.receipts.length).toBeGreaterThanOrEqual(2)
    expect(rep.ok).toBe(false)
    expect(rep.findings).toHaveLength(3)
    expect(rep.findings.some((f) => f.missingKeys?.some((k) => k === "constructor" || k === "prototype"))).toBe(true)
    expect(rep.findings.some((f) => f.missingKeys?.includes("__proto__"))).toBe(true)
  })
})
