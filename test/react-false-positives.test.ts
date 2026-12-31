// lemmascript-exempt(test-harness): Regression tests for React verifier false positives (StrictMode teardown, guarded effect termination, ref purity).
import { describe, expect, test } from "bun:test"
import { detectExpoOfflineSyncInput } from "../src/frameworks/expo/compose"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
import { verifyPingPong } from "../src/verify/deep/react-tree/ping-pong"
import { verifyTransitionsSuspense } from "../src/verify/deep/react-tree/transitions-suspense"
import { verifyReactComponent } from "../src/verify/react/index"

describe("React formal verifier false-positive regressions", () => {
  test("strict-mode-idempotency accepts .remove(), .unsubscribe(), .close(), .disconnect(), returned unsub, and conditional returns", async () => {
    const clean = `
      export function NativeListeners({ visible }: { visible: boolean }) {
        useEffect(() => {
          const sub = AppState.addEventListener("change", () => {})
          return () => sub.remove()
        }, [])
        useEffect(() => {
          const unsub = store.subscribe(() => {})
          return unsub
        }, [])
        useEffect(() => {
          const unsub2 = emitter.on("tick", () => {})
          return () => unsub2()
        }, [])
        useEffect(() => {
          const ws = socket.subscribe(() => {})
          return () => ws.close()
        }, [])
        useEffect(() => {
          if (visible) {
            const timer = setTimeout(() => {}, 250)
            return () => clearTimeout(timer)
          }
        }, [visible])
        useEffect(() => {
          const timers = [setTimeout(() => {}, 100), setTimeout(() => {}, 200)]
          return () => timers.forEach(clearTimeout)
        }, [])
        return <div />
      }
    `
    const res = await verifyReactComponent(clean, { skipSmt: true })
    expect(res.findings.filter((f) => f.code === "strictmode-resource-leak")).toHaveLength(0)

    const leaky = `
      export function LeakyListener() {
        useEffect(() => {
          AppState.addEventListener("change", () => {})
        }, [])
        return <div />
      }
    `
    const leakyRes = await verifyReactComponent(leaky, { skipSmt: true })
    expect(leakyRes.findings.filter((f) => f.code === "strictmode-resource-leak")).toHaveLength(1)
  })

  test("effect-termination allows early-return guarded and event-callback updates while catching unconditional loops", async () => {
    const guarded = `
      export function GuardedEffects({ pending }: { pending: boolean }) {
        const [visible, setVisible] = useState(false)
        const [guardingTaps, setGuardingTaps] = useState(false)
        const [loadedAt, setLoadedAt] = useState<number | null>(null)
        useEffect(() => {
          if (!pending || visible) return
          const timer = setTimeout(() => {
            setVisible(true)
          }, 450)
          return () => clearTimeout(timer)
        }, [pending, visible])
        useEffect(() => {
          if (!guardingTaps) return
          const timer = setTimeout(() => setGuardingTaps(false), 200)
          return () => clearTimeout(timer)
        }, [guardingTaps])
        useEffect(() => {
          if (!pending || loadedAt !== null) return
          setLoadedAt(Date.now())
        }, [pending, loadedAt])
        useEffect(() => {
          const onResize = () => setVisible(false)
          window.addEventListener("resize", onResize)
          return () => window.removeEventListener("resize", onResize)
        }, [visible])
        return <div>{String(visible)}{String(guardingTaps)}{loadedAt}</div>
      }
    `
    const okRes = await verifyReactComponent(guarded, { skipSmt: true })
    expect(okRes.findings.filter((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toHaveLength(0)

    const realLoop = `
      export function InfiniteCounter() {
        const [count, setCount] = useState(0)
        useEffect(() => {
          setCount(count + 1)
        }, [count])
        return <div>{count}</div>
      }
    `
    const loopRes = await verifyReactComponent(realLoop, { skipSmt: true })
    expect(loopRes.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)
  })

  test("ref-purity allows lazy initialization and idempotent latest-callback/value refs while catching impure mutations", async () => {
    const clean = `
      export function PureRefs({ onClose, data }: { onClose: () => void; data: string | null }) {
        const onCloseRef = useRef(onClose)
        onCloseRef.current = onClose
        const lastData = useRef<string | null>(null)
        if (data) lastData.current = data
        const boxRef = useRef<{ ready: boolean } | null>(null)
        if (boxRef.current === null) {
          boxRef.current = { ready: true }
        }
        const lazyRef = useRef<Map<string, number> | null>(null)
        if (lazyRef.current == null) lazyRef.current = new Map()
        const snapRef = useRef<{ ok: boolean }>({ ok: false })
        snapRef.current = { ok: data !== null }
        return <button onClick={() => onCloseRef.current()}>{lastData.current}</button>
      }
    `
    const okRes = await verifyReactComponent(clean, { skipSmt: true })
    expect(okRes.findings.filter((f) => f.code === "use-ref-render-mutation")).toHaveLength(0)

    const impure = `
      export function ImpureRenderCounter() {
        const countRef = useRef(0)
        countRef.current = countRef.current + 1
        return <div>{countRef.current}</div>
      }
    `
    const badRes = await verifyReactComponent(impure, { skipSmt: true })
    expect(badRes.findings.some((f) => f.code === "use-ref-render-mutation")).toBe(true)
  })

  test("skips SolidJS modules and JSX values inside .map() object configs", async () => {
    const solid = `
      import { createSignal } from "solid-js"
      export function SolidButtons() {
        const [sizes, setSizes] = createSignal([0.5, 0.5])
        return <div>{[["Equal", [0.5, 0.5]]].map(([label, value]) => <button onClick={() => setSizes(value as number[])}>{label}</button>)}{sizes()[0]}</div>
      }
    `
    const solidRes = await verifyReactComponent(solid, { skipSmt: true })
    expect(solidRes.findings).toHaveLength(0)

    const objMap = `
      import React from "react"
      export function Picker({ items }: { items: { id: string; label: string }[] }) {
        const options = items.map((x) => ({ value: x.id, label: x.label, icon: <Glyph id={x.id} /> }))
        return <div>{options.map((o) => <span key={o.value}>{o.icon}</span>)}</div>
      }
    `
    const objRes = await verifyReactComponent(objMap, { skipSmt: true })
    expect(objRes.findings.filter((f) => f.code === "unstable-list-key")).toHaveLength(0)
  })

  test("strict-mode-idempotency accepts direct returned subscriptions, .destroy() receivers, and rescheduled timers", async () => {
    const clean = `
      export function CleanTeardowns({ navigation, src }: { navigation: any; src: string }) {
        const ws = useRef<any>(null)
        useEffect(() => {
          return remotePostQueue.subscribe(() => {})
        }, [])
        useEffect(() => {
          const parent = navigation.getParent()
          return parent?.addListener("blur", () => {})
        }, [navigation])
        useEffect(() => {
          ws.current.on("audioprocess", () => {})
          ws.current.on("finish", () => {})
          return () => {
            ws.current.destroy()
          }
        }, [src])
        useEffect(() => {
          let timer: ReturnType<typeof setTimeout>
          const attempt = () => {
            timer = setTimeout(attempt, 100)
          }
          timer = setTimeout(attempt, 100)
          return () => clearTimeout(timer)
        }, [])
        return <div />
      }
    `
    const res = await verifyReactComponent(clean, { skipSmt: true })
    expect(res.findings.filter((f) => f.code === "strictmode-resource-leak")).toHaveLength(0)
  })

  test("effect-termination and async-unmount-race accept optional-chaining deps, ref props, alive/closed guards", async () => {
    const clean = `
      export function OptionalAndAlive({
        celebration,
        receipt,
        atEnd,
        isAtBottom,
      }: {
        celebration?: { newRank: string }
        receipt?: { previewId: string }
        atEnd: { current: boolean }
        isAtBottom: boolean
      }) {
        const [msg, setMsg] = useState("")
        const [open, setOpen] = useState(false)
        const rank = useMemo(() => celebration?.newRank ?? null, [celebration?.newRank])
        useEffect(() => {
          if (receipt?.previewId) setMsg(receipt.previewId)
        }, [receipt?.previewId])
        useEffect(() => {
          if (isAtBottom) atEnd.current = true
        }, [isAtBottom])
        useEffect(() => {
          let alive = true
          load().then((x) => {
            if (!alive) return
            setMsg(x)
          })
          return () => { alive = false }
        }, [])
        useEffect(() => {
          let closed = false
          const run = async () => {
            const ok = await check()
            if (closed) return
            setOpen(ok)
          }
          void run()
          return () => { closed = true }
        }, [])
        return <div>{rank}{msg}{String(open)}</div>
      }
    `
    const res = await verifyReactComponent(clean, { skipSmt: true })
    expect(res.findings.filter((f) => f.code === "missing-effect-dep")).toHaveLength(0)
    expect(res.findings.filter((f) => f.code === "async-unmount-race")).toHaveLength(0)
  })

  test("bailout-contracts allows latest ref syncs and unary negation while catching literal writes and ++", async () => {
    const clean = `
      import { useRef } from "react"
      export function LatestRefs({ onClose, data }: { onClose: () => void; data: { a: number } }) {
        const onCloseRef = useRef(onClose)
        onCloseRef.current = onClose
        const boxRef = useRef({ data })
        boxRef.current = { data }
        const pending = useRef(false)
        const autoRef = useRef<object | null>(null)
        if (onClose && !autoRef.current) autoRef.current = { ready: true }
        return <button disabled={!!pending.current} onClick={() => onCloseRef.current()}>ok</button>
      }
    `
    const cleanRes = await verifyBailoutContracts([{ path: "LatestRefs.tsx", code: clean }])
    expect(cleanRes.findings.filter((f) => f.code === "react-strict-mode-render-write")).toHaveLength(0)

    const bad = `
      import { useRef } from "react"
      export function ImpureInc() {
        const countRef = useRef(0)
        countRef.current++
        return <div>{countRef.current}</div>
      }
    `
    const badRes = await verifyBailoutContracts([{ path: "ImpureInc.tsx", code: bad }])
    expect(badRes.findings.filter((f) => f.code === "react-strict-mode-render-write")).toHaveLength(1)
  })

  test("ping-pong ignores nested function declarations, effect timers, and functional updaters", async () => {
    const clean = `
      import React, { useEffect, useState } from "react"
      export function HitlCard({ visible }: { visible: boolean }) {
        const [picked, setPicked] = useState<string[]>([])
        const [held, setHeld] = useState(visible)
        const [phase, setPhase] = useState("idle")
        if (visible && !held) setHeld(true)
        function toggleChoice(id: string) {
          setPicked((cur) => (cur.includes(id) ? cur.filter((x) => x !== id) : [...cur, id]))
        }
        useEffect(() => {
          if (visible || !held) return
          const t = setTimeout(() => setHeld(false), 100)
          return () => clearTimeout(t)
        }, [visible, held])
        useEffect(() => {
          if (visible && phase === "idle") {
            setPhase((cur) => (cur === "idle" ? "shown" : cur))
          }
        }, [visible, phase])
        return <button onClick={() => toggleChoice("a")}>{picked.length}{phase}</button>
      }
    `
    const res = await verifyPingPong([{ path: "HitlCard.tsx", code: clean }])
    expect(res.findings.filter((f) => f.code === "react-tree-ping-pong-divergence")).toHaveLength(0)
  })

  test("error-boundary does not treat bare useRouter or React Native <View> as a dynamic route entity view", async () => {
    const res = await verifyTransitionsSuspense([
      {
        path: "src/StoreScreen.tsx",
        code: `
          export function StoreScreen() {
            const router = useRouter()
            return <ErrorBoundary fallback={<p>Err</p>}><View><button onClick={() => router.back()}>Back</button></View></ErrorBoundary>
          }
        `,
      },
    ])
    expect(res.findings.filter((f) => f.code === "react-error-boundary-async-or-event")).toHaveLength(0)
  })

  test("expo offline sync cue ignores comments and string literals", () => {
    const testScript = `
      // Across sleep, a sync retry waits out backoff
      module.later("registerSync", ["tag": "outbox"])
    `
    expect(detectExpoOfflineSyncInput("packages/background/test/apple.mjs", testScript)).toBeUndefined()
  })
})
