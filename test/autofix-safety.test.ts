import { afterEach, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import type { ReceiptFinding } from "../src/receipt"
import { applyAutofixes, type AutofixOptions } from "../src/verify/autofix"

const dirs: string[] = []
const execute = async (code: string, source: string, mark: string, extra: Partial<AutofixOptions> = {}, message = "Test finding.") => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-autofix-negative-"))
  dirs.push(root)
  const file = "view.tsx"
  const path = join(root, file)
  writeFileSync(path, source)
  const offset = source.lastIndexOf(mark)
  expect(offset).toBeGreaterThanOrEqual(0)
  const line = source.slice(0, offset).split("\n").length
  const column = offset - source.lastIndexOf("\n", offset)
  const item: ReceiptFinding = { code, location: `${file}:${line}`, column, message, severity: "error" }
  const result = await applyAutofixes([item], { baseDir: root, ...extra })
  return { count: result.appliedCount, output: readFileSync(path, "utf8") }
}

const unchanged = async (code: string, source: string, mark: string, extra?: Partial<AutofixOptions>, message?: string): Promise<void> => {
  expect(await execute(code, source, mark, extra, message)).toEqual({ count: 0, output: source })
}

afterEach(() => {
  for (const dir of dirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

test("scroll cancellation, local aliases named like safe handlers, and native API replacements block passive edits", async () => {
  const code = "deep/jank/non-passive-scroll-listener"
  const mark = "el.addEventListener"
  const cases = [
    [
      "const handle = () => {}",
      "function install(el: HTMLElement) {",
      "  const handle = (event: Event) => { event.preventDefault() }",
      '  el.addEventListener("wheel", handle)',
      "}",
    ].join("\n"),
    ["function cancel(e: Event) { e.preventDefault() }", "function install(el: HTMLElement) {", '  el.addEventListener("wheel", e => cancel(e))', "}"].join("\n"),
    'function install(el: HTMLElement) { el.addEventListener("touchmove", e => { e.returnValue = false }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", e => e["preventDefault"]()) }',
    'function install(el: HTMLElement) { el.addEventListener("scroll", () => {}) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { get passive() { return false } }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { ["capture"]: true }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { ...opts }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { passive: false, passive: true }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { passive: true }) }',
    'function install(el: HTMLElement) { el.addEventListener("wheel", () => {}, { __proto__: options }) }',
    'function install(el: HTMLElement) { el.addEventListener = custom; el.addEventListener("wheel", () => {}) }',
    'function install(el: HTMLElement) { el = custom as HTMLElement; el.addEventListener("wheel", () => {}) }',
    'interface HTMLElement { addEventListener(...args: unknown[]): void }; function install(el: HTMLElement) { el.addEventListener("wheel", () => {}) }',
  ]
  for (const source of cases) await unchanged(code, source, mark)
})

test("passive option insertion keeps boolean capture and all existing comment trivia", async () => {
  const code = "deep/jank/non-passive-scroll-listener"
  const source = [
    'const el = document.createElement("div")',
    'el.addEventListener("wheel", () => {}, true /* keep capture */)',
    'el.addEventListener("touchmove", () => {}, {',
    "  // capture before other listeners",
    "  capture: true,",
    "})",
    "",
  ].join("\r\n")
  const [first] = source.split("\r\n").slice(1)
  const a = await execute(code, source, first!)
  expect(a.count).toBe(1)
  expect(a.output).toBe(source.replace("true /* keep capture */", "{ capture: true, passive: true } /* keep capture */"))
  const b = await execute(code, source, 'el.addEventListener("touchmove"')
  expect(b.count).toBe(1)
  expect(b.output).toBe(source.replace("\r\n  // capture", "\r\n  passive: true,\r\n  // capture"))
})

test("timer cleanup declines shadowed hooks, shadowed native APIs, and listeners owned outside the effect", async () => {
  const code = "react/strict-mode-idempotency"
  await unchanged(code, "const useEffect = local; useEffect(() => { setInterval(() => {}, 10) }, [])", "setInterval")
  await unchanged(code, 'import { useEffect } from "react"; useEffect(() => { const clearInterval = custom; setInterval(() => {}, 10) }, [])', "setInterval")
  await unchanged(code, 'import { useEffect } from "react"; useEffect(() => { const window = injected; window.setInterval(() => {}, 10) }, [])', "window.setInterval")
  await unchanged(code, 'import { useEffect } from "react"; window.clearInterval = custom; useEffect(() => { window.setInterval(() => {}, 10) }, [])', "window.setInterval")
  await unchanged(code, 'import { useEffect } from "react"; const shared = () => {}; useEffect(() => { window.addEventListener("click", shared) }, [])', "window.addEventListener")
  await unchanged(
    code,
    'import { useEffect } from "react"; useEffect(() => { const shared = () => {}; storeHandle(shared); window.addEventListener("click", shared) }, [])',
    "window.addEventListener"
  )
  await unchanged(code, 'import { useEffect } from "react"; useEffect(() => { setInterval(() => {}, 10); return close }, [])', "setInterval")
})

test("an async setter repair requires a native promise, local state binding, and removable effect lifetime", async () => {
  const code = "react/async-unmount-race"
  const prefix = 'import { useEffect, useState } from "react"; function View(){ const [value, put] = useState(0); useEffect(() => { '
  for (const inner of [
    "fakePromise.then(x => put(x))",
    "Promise.resolve(1).then(x => { const put = log; put(x) })",
    "Promise.resolve(1).then(x => put(x.getValue()))",
    "Promise.resolve(1).then(put, put)",
    "Promise.resolve(1).then(x => put(x)); return alreadyClean",
  ]) {
    const mark = inner.endsWith("then(put, put)") ? "Promise.resolve" : "put(x"
    await unchanged(code, `${prefix}${inner} }, []); return <div>{value}</div> }`, mark)
  }
})

test("lost updates decline fake setters, disjoint calls, reference escape, and side-effecting operands", async () => {
  const code = "react/lost-updates"
  const prefix = 'import { useState } from "react"; function View() { const [n, put] = useState(0); '
  const suffix = "; return <div>{n}</div> }"
  for (const body of [
    "const handler = () => { const put = log; put(n + 1); put(n + 1) }",
    "const handler = () => { put(n + measure()); put(n + measure()) }",
    "const handler = () => { put(n + 1); work(); put(n + 1) }",
    "consume(put); const handler = () => { put(n + 1); put(n + 1) }",
    "const handler = () => { put(n + other); put(n + 1) }",
  ])
    await unchanged(code, prefix + body + suffix, "put(n")
})

test("JSX repairs decline spreads, ambiguous keys, markup, given opener policies and custom controls", async () => {
  for (const source of [
    'const View = () => <a target="_blank" {...props}>Open</a>',
    'const View = () => <a target="_blank" rel={configured}>Open</a>',
    'const View = () => <a target="_blank" rel="opener">Open</a>',
    'const View = () => <a target="_blank" rel="noreferrer">Open</a>',
    'const View = () => <a target="_blank" target="_self">Open</a>',
  ])
    await unchanged("security/noopener", source, "<a")

  for (const attrs of ["{...props}", 'role="menuitem"', "tabIndex={-1}", 'aria-disabled="true"', "contentEditable"]) {
    await unchanged("non-control-click", `const View = () => <div onClick={() => {}} ${attrs}>Click</div>`, "onClick")
  }
  await unchanged("non-control-click", 'const View = () => <div onClick="invalid">Click</div>', "onClick")
  await unchanged("non-control-click", "const View = () => <div onClick={() => {}}><button>Nested</button></div>", "onClick")
  await unchanged("non-control-click", "const View = () => <button><span onClick={() => open()}>Nested</span></button>", "onClick")
  await unchanged("non-control-click", "const View = () => <span onClick={(event) => { if (event.isTrusted) open() }}>Open</span>", "onClick")

  for (const value of ['"<em>Hello</em>"', '"Have &amp; keep"', "input", "/* localized */ 'Hello'"]) {
    await unchanged("dangerous-html", `const View = () => <div dangerouslySetInnerHTML={{__html: ${value}}}/>`, "dangerouslySetInnerHTML")
  }
  for (const values of ['["1", 1]', '[{ id: "same" }, { id: "same" }]', "sourceItems", '[{ get id() { return createId() } }, { id: "fixed" }]']) {
    await unchanged("react/unstable-list-key", `const View = () => <ul>{${values}.map(item => <li>{label(item)}</li>)}</ul>`, "<li>")
  }
})

test("exact origin repair honors the configured policy, canonical origins and comment boundaries", async () => {
  const code = "core/postmessage-sandbox"
  const source = 'window.addEventListener("message", (event) => { if (!event.origin.startsWith("https://ui.example.test")) return; consume(event.data) })'
  for (const allowedOrigins of [
    [],
    ["https://other.example.test"],
    ["https://ui.example.test", "http://UPPER.example.test"],
    ["https://ui.example.test", "https://ui.example.test:443"],
    ["https://ui.example.test", "https://ui.example.test:8443"],
  ])
    await unchanged(code, source, "(event)", { allowedOrigins })
  const policy = { allowedOrigins: ["https://ui.example.test"] }
  await unchanged(code, source.replace(".startsWith(", ".startsWith(/* trust */ "), "(event)", policy)
  await unchanged(code, source.replace("https://ui.example.test", "https://ui.example.test:443"), "(event)", policy)
  await unchanged(code, `const window = injected; ${source}`, "(event)", policy)
})

test("prototype guards preserve side effects and require a real string key, source binding and write diagnostic", async () => {
  const code = "core/proto-clobber"
  const mark = "target[key] ="
  const message = 'Dynamic write "target[key] = ..." lacks dominating guard excluding constructor.'
  await unchanged(code, "function copy(target: Record<string, number>, key: string) { target[key] = 1 }", mark, {}, message)
  await unchanged(code, "function copy(target: Record<string, number>, source: object) { for (const key in source) { target[key] = read() } }", mark, {}, message)
  await unchanged(code, "function copy(target: Record<string, number>, source: object) { for (const key in source) { if (ok) target[key] = 1 } }", mark, {}, message)
  await unchanged(code, "function copy(source: object) { for (const key in source) { target[key] = 1; const target = injected } }", mark, {}, message)
  await unchanged(code, "function copy(target: Record<string, number>, source: object) { for (const key in source) { target[key] = 1 } }", mark)
})

test("JSDoc cleanup declines a shadowed implementation, a discarded non-function and an effect that already returns cleanup", async () => {
  const code = "core/jsdoc-cleanup-leak"
  const cleanup = 'import { useEffect } from "react";\n/** @screenproof-cleanup */\nfunction subscribe() { return () => {} }\n'
  await unchanged(code, cleanup + "useEffect(() => { const subscribe = custom; subscribe() }, [])", "subscribe()")
  await unchanged(code, cleanup + "useEffect(() => { subscribe(); return existing }, [])", "subscribe()")
  await unchanged(code, cleanup + "useEffect(() => { const dispose = subscribe(); return dispose }, [])", "subscribe()")
  await unchanged(code, cleanup + "useEffect(() => { useLater(() => dispose()); const dispose = subscribe() }, [])", "subscribe()")
  await unchanged(code, cleanup.replace("return () => {}", "return 1") + "useEffect(() => { subscribe() }, [])", "subscribe()")
  await unchanged(code, cleanup + "subscribe = other; useEffect(() => { subscribe() }, [])", "subscribe()")
})
