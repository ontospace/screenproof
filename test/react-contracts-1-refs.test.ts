// React contract verification tests: ref lifecycle.
import { describe, expect, test } from "bun:test"
import { verifyRefsLifecycle } from "../src/verify/deep/react-tree/refs-lifecycle"
import { assertLegibleFinding as assertLegible } from "./helpers/react-contract-asserts"

describe("verifyRefsLifecycle", () => {
  test("flags React 19 implicit-return callback refs and allows block bodies", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "RefCbBad.tsx",
        code: `
          import { useRef } from "react"
          export const C = () => {
            const elRef = useRef<HTMLDivElement | null>(null)
            return <div ref={(el) => (elRef.current = el)} />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-callback-ref-implicit-return")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "RefCbOk.tsx",
        code: `
          import { useRef } from "react"
          export const C = () => {
            const elRef = useRef<HTMLDivElement | null>(null)
            return <div ref={(el) => { elRef.current = el }} />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-callback-ref-implicit-return")).toHaveLength(0)
  })

  test("flags stale ref reads inside effect cleanup and allows captured locals and writes", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "StaleRef.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const btnRef = useRef<HTMLButtonElement | null>(null)
            useEffect(() => {
              const onClick = () => {}
              btnRef.current?.addEventListener("click", onClick)
              return () => { btnRef.current?.removeEventListener("click", onClick) }
            }, [])
            return <button ref={btnRef} />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "CapturedRef.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const btnRef = useRef<HTMLButtonElement | null>(null)
            const mountedRef = useRef(true)
            useEffect(() => {
              const node = btnRef.current
              return () => {
                mountedRef.current = false
                node?.blur()
              }
            }, [])
            return <button ref={btnRef} />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")).toHaveLength(0)

    const imperativeRefs = await verifyRefsLifecycle([
      {
        path: "ImperativeCleanup.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const active = useRef<AbortController | null>(null)
            const visit = useRef<{ close: () => void } | undefined>(undefined)
            const seq = useRef(0)
            useEffect(() => {
              return () => {
                active.current?.abort()
                active.current = null
                visit.current?.close()
                seq.current += 1
                seq.current++
              }
            }, [])
            return <div />
          }
        `,
      },
    ])
    expect(imperativeRefs.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")).toHaveLength(0)
  })

  test("flags useImperativeHandle missing deps array and allows explicit deps", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "ImpBad.tsx",
        code: `
          import { useImperativeHandle } from "react"
          export const C = ({ ref }: { ref: any }) => {
            useImperativeHandle(ref, () => ({ focus: () => {} }))
            return <input />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-imperative-handle-missing-deps")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "ImpOk.tsx",
        code: `
          import { useImperativeHandle } from "react"
          export const C = ({ ref }: { ref: any }) => {
            useImperativeHandle(ref, () => ({ focus: () => {} }), [])
            return <input />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-imperative-handle-missing-deps")).toHaveLength(0)
  })
})
