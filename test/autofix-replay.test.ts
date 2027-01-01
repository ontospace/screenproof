import { expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import * as ts from "../src/lang/ts"
import { applyAutofixes } from "../src/verify/autofix"

interface ViewNode {
  readonly tag: string
  readonly props: Readonly<Record<string, unknown>>
  readonly children: readonly unknown[]
}

const replayView = async (source: string, hooks?: object, window?: object, action?: () => void): Promise<ViewNode> => {
  const outputText = await ts.transpileModule(source, "view.tsx", {
    jsx: ts.JsxEmit.React,
    jsxFactory: "render",
    target: ts.ScriptTarget.ES2024,
    module: ts.ModuleKind.CommonJS,
  })
  const exports: { View?: () => ViewNode } = {}
  const require = (name: string) => {
    if (name !== "react" || hooks === undefined) throw new Error(`Unexpected replay import ${name}`)
    return hooks
  }
  const render = (tag: string, props: Readonly<Record<string, unknown>> | null, ...children: readonly unknown[]): ViewNode => ({ tag, props: props ?? {}, children })
  new Function("exports", "require", "render", "window", "record", outputText)(exports, require, render, window, action)
  return exports.View!()
}

const repair = async (source: string, code: string, target: string): Promise<string> => {
  const baseDir = mkdtempSync(join(tmpdir(), "screenproof-replay-autofix-"))
  const file = "view.tsx"
  const path = join(baseDir, file)
  try {
    writeFileSync(path, source)
    const offset = source.lastIndexOf(target)
    expect(offset).toBeGreaterThanOrEqual(0)
    const line = source.slice(0, offset).split("\n").length
    const column = offset - source.lastIndexOf("\n", offset)
    const result = await applyAutofixes([{ code, column, severity: "error", location: `${file}:${line}`, message: "Replay fixture." }], { baseDir })
    expect(result.appliedCount).toBeGreaterThan(0)
    return readFileSync(path, "utf8")
  } finally {
    rmSync(baseDir, { recursive: true, force: true })
  }
}

test("keyboard repair preserves pointer handling and activates the exact click target with Enter or Space", async () => {
  const source = 'export const View = () => <span className="original" onClick={() => record()}>Open tool</span>'
  let clicks = 0
  const record = () => {
    clicks++
  }
  const before = await replayView(source, undefined, undefined, record)
  const next = await replayView(await repair(source, "non-control-click", "onClick"), undefined, undefined, record)
  expect(next.tag).toBe(before.tag)
  expect(next.children).toEqual(before.children)
  expect(next.props.className).toBe(before.props.className)
  expect(next.props.role).toBe("button")
  expect(next.props.tabIndex).toBe(0)
  const pointer = (node: ViewNode) => (node.props.onClick as () => void)()
  pointer(before)
  pointer(next)
  expect(clicks).toBe(2)
  const press = (key: string, repeat = false, defaultPrevented = false, ctrlKey = false): boolean => {
    const event = {
      key,
      repeat,
      defaultPrevented,
      ctrlKey,
      preventDefault() {
        this.defaultPrevented = true
      },
      currentTarget: { click: () => pointer(next) },
    }
    ;(next.props.onKeyDown as (arg: typeof event) => void)(event)
    return event.defaultPrevented
  }
  expect(press("Enter")).toBe(true)
  expect(press(" ")).toBe(true)
  expect(press(" ", true)).toBe(true)
  expect(press("Escape")).toBe(false)
  expect(press("Enter", false, true)).toBe(true)
  expect(press("Enter", false, false, true)).toBe(false)
  expect(clicks).toBe(4)
})

test("two queued state replacements replay as two functional updates, with one observable handler call", async () => {
  const source = [
    'import { useState } from "react"',
    "export function View() {",
    "  const [count, update] = useState(-0)",
    "  return <button onClick={(event: { record(): void }) => {",
    "    event.record()",
    "    update(count + 1)",
    "    update(count + 2)",
    "  }}>{count}</button>",
    "}",
  ].join("\n")
  const next = await repair(source, "react/lost-updates", "update(count + 2)")
  const run = async (input: string): Promise<{ readonly state: number; readonly events: number }> => {
    let state = -0
    let events = 0
    const queue: (number | ((prev: number) => number))[] = []
    const element = await replayView(input, { useState: () => [state, (change: number | ((prev: number) => number)) => queue.push(change)] })
    ;(element.props.onClick as (arg: { record(): void }) => void)({
      record() {
        events++
      },
    })
    for (const change of queue) state = typeof change === "function" ? change(state) : change
    return { state, events }
  }
  expect(await run(source)).toEqual({ state: 2, events: 1 })
  expect(await run(next)).toEqual({ state: 3, events: 1 })
})

test("async guard allows the original setter on a live effect and blocks only the post-cleanup completion", async () => {
  const source = [
    'import { useEffect, useState } from "react"',
    "export const View = () => {",
    "  const [value, save] = useState(0)",
    "  useEffect(() => {",
    "    Promise.resolve(7).then((value) => save(value))",
    "  }, [])",
    "  return <div>{value}</div>",
    "}",
  ].join("\n")
  const fixed = await repair(source, "react/async-unmount-race", "save(value)")
  const run = async (input: string, unmount: boolean): Promise<readonly number[]> => {
    let effect: (() => (() => void) | undefined) | undefined
    const writes: number[] = []
    await replayView(input, {
      useEffect: (setup: () => (() => void) | undefined) => {
        effect = setup
      },
      useState: () => [
        0,
        (value: number) => {
          writes.push(value)
        },
      ],
    })
    // Start the effect after the asynchronous compile step, so that the cleanup comes before the promise settles.
    const cleanup = effect?.()
    if (unmount) cleanup?.()
    await Promise.resolve()
    return writes
  }
  expect(await run(source, true)).toEqual([7])
  expect(await run(fixed, false)).toEqual([7])
  expect(await run(fixed, true)).toEqual([])
})

test("timer cleanup receives the handle returned by the original receiver once per mounted instance", async () => {
  const source = [
    'import { useEffect } from "react"',
    "export const View = () => {",
    "  useEffect(() => { window.setInterval(() => {}, 200) }, [])",
    "  return <div>Timer</div>",
    "}",
  ].join("\n")
  const fixed = await repair(source, "react/strict-mode-idempotency", "window.setInterval")
  const run = async (input: string): Promise<{ readonly live: readonly number[]; readonly cleared: readonly number[] }> => {
    let next = 100
    let cleanup: (() => void) | undefined
    const live = new Set<number>()
    const cleared: number[] = []
    const window = {
      setInterval(_callback: () => void, interval: number) {
        expect(this).toBe(window)
        expect(interval).toBe(200)
        live.add(next)
        return next++
      },
      clearInterval(timer: number) {
        expect(this).toBe(window)
        live.delete(timer)
        cleared.push(timer)
      },
    }
    for (const mount of [100, 101]) {
      await replayView(
        input,
        {
          useEffect: (setup: () => (() => void) | undefined) => {
            cleanup = setup()
          },
        },
        window
      )
      expect(live.has(mount)).toBe(true)
      cleanup?.()
    }
    return { live: [...live], cleared }
  }
  expect(await run(source)).toEqual({ live: [100, 101], cleared: [] })
  expect(await run(fixed)).toEqual({ live: [], cleared: [100, 101] })
})
