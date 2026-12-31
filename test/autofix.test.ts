import { afterEach, describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import ts from "typescript"
import type { ReceiptFinding } from "../src/receipt"
import { applyAutofixes, type AutofixDiff, type AutofixOptions, type AutofixResult } from "../src/verify/autofix"

const tempDirs: string[] = []

const makeDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-autofix-"))
  tempDirs.push(dir)
  return dir
}

const write = (dir: string, rel: string, content: string): string => {
  const abs = join(dir, rel)
  writeFileSync(abs, content, "utf8")
  return abs
}

const finding = (code: string, location: string): ReceiptFinding => ({
  severity: "error",
  code,
  location,
  message: `Test finding for ${code}`,
})

const assertParsesCleanly = (fileName: string, content: string): void => {
  const kind = fileName.endsWith(".tsx") ? ts.ScriptKind.TSX : fileName.endsWith(".jsx") ? ts.ScriptKind.JSX : ts.ScriptKind.TS
  const sf = ts.createSourceFile(fileName, content, ts.ScriptTarget.ES2024, true, kind)
  const diags = (sf as ts.SourceFile & { readonly parseDiagnostics?: readonly object[] }).parseDiagnostics ?? []
  expect(diags).toHaveLength(0)
}

const runAndCheckIdempotent = (dir: string, rel: string, findings: readonly ReceiptFinding[], opts?: Partial<AutofixOptions>): { first: AutofixResult; content: string } => {
  const abs = join(dir, rel)
  const first: AutofixResult = applyAutofixes(findings, { baseDir: dir, ...opts })
  const content = readFileSync(abs, "utf8")
  assertParsesCleanly(rel, content)
  if (!opts?.dryRun) {
    const second: AutofixResult = applyAutofixes(findings, { baseDir: dir, ...opts })
    expect(second.appliedCount).toBe(0)
    expect(second.diffs).toHaveLength(0)
    expect(readFileSync(abs, "utf8")).toBe(content)
  }
  return { first, content }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("applyAutofixes general safety", () => {
  test("dryRun reports diffs without modifying disk and preserves exported types", () => {
    const dir = makeDir()
    const orig = `window.addEventListener("scroll", onScroll)\n`
    const abs = write(dir, "scroll.ts", orig)
    const res = applyAutofixes([finding("deep/jank/non-passive-scroll-listener", "scroll.ts:1")], { baseDir: dir, dryRun: true })
    expect(res.appliedCount).toBe(1)
    expect(res.fixedFiles).toEqual(["scroll.ts"])
    const diff: AutofixDiff = res.diffs[0]!
    expect(diff.code).toBe("deep/jank/non-passive-scroll-listener")
    expect(diff.after).toContain("{ passive: true }")
    expect(readFileSync(abs, "utf8")).toBe(orig)
  })

  test("skips files with invalid TypeScript syntax and path traversal", () => {
    const dir = makeDir()
    const bad = `const x = (1 + ;\nwindow.addEventListener("scroll", onScroll)\n`
    const abs = write(dir, "broken.ts", bad)
    const res = applyAutofixes([finding("deep/jank/non-passive-scroll-listener", "broken.ts:2"), finding("deep/jank/non-passive-scroll-listener", "../outside.ts:1")], {
      baseDir: dir,
    })
    expect(res.appliedCount).toBe(0)
    expect(res.fixedFiles).toEqual([])
    expect(readFileSync(abs, "utf8")).toBe(bad)
  })
})

describe("Rule 1: deep/jank/non-passive-scroll-listener", () => {
  test("adds { passive: true } to 2-arg, empty object, populated object, trailing comma, and multi-line calls", () => {
    const dir = makeDir()
    const src = [
      `window.addEventListener("scroll", onScroll)`,
      `el.addEventListener("wheel", onWheel, {})`,
      `el.addEventListener("touchstart", onTouch, { capture: true })`,
      `el.addEventListener("touchmove", onMove, { capture: true, })`,
      `window.addEventListener(`,
      `  "scroll",`,
      `  onScrollMulti,`,
      `)`,
    ].join("\n")
    write(dir, "listeners.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "listeners.ts", [
      finding("deep/jank/non-passive-scroll-listener", "listeners.ts:1"),
      finding("deep/jank/non-passive-scroll-listener", "listeners.ts:2"),
      finding("deep/jank/non-passive-scroll-listener", "listeners.ts:3"),
      finding("deep/jank/non-passive-scroll-listener", "listeners.ts:4"),
      finding("deep/jank/non-passive-scroll-listener", "listeners.ts:5"),
    ])
    expect(first.appliedCount).toBe(5)
    expect(content).toContain(`window.addEventListener("scroll", onScroll, { passive: true })`)
    expect(content).toContain(`el.addEventListener("wheel", onWheel, { passive: true })`)
    expect(content).toContain(`el.addEventListener("touchstart", onTouch, { capture: true, passive: true })`)
    expect(content).toContain(`el.addEventListener("touchmove", onMove, { capture: true, passive: true })`)
    expect(content).toContain(`onScrollMulti, { passive: true }`)
  })

  test("skips inline or local identifier listeners calling preventDefault and existing passive/spread options", () => {
    const dir = makeDir()
    const src = [
      `const blockScroll = (e: Event) => { e.preventDefault() }`,
      `window.addEventListener("scroll", (e) => { e.preventDefault() })`,
      `window.addEventListener("wheel", blockScroll)`,
      `window.addEventListener("touchstart", onTouch, { passive: false })`,
      `window.addEventListener("touchmove", onMove, { ...opts })`,
      `window.addEventListener("scroll", onScroll, true)`,
    ].join("\n")
    write(dir, "skip-scroll.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "skip-scroll.ts", [
      finding("deep/jank/non-passive-scroll-listener", "skip-scroll.ts:2"),
      finding("deep/jank/non-passive-scroll-listener", "skip-scroll.ts:3"),
      finding("deep/jank/non-passive-scroll-listener", "skip-scroll.ts:4"),
      finding("deep/jank/non-passive-scroll-listener", "skip-scroll.ts:5"),
      finding("deep/jank/non-passive-scroll-listener", "skip-scroll.ts:6"),
    ])
    expect(first.appliedCount).toBe(0)
    expect(content).toBe(src)
  })
})

describe("Rule 2: react/lost-updates", () => {
  test("converts +, -, *, and ! updates across multiple statements on the same setter/state pair", () => {
    const dir = makeDir()
    const src = [`const inc = () => {`, `  setCount(count + 1)`, `  setCount(count - 2)`, `  setCount(count * 3)`, `  setOpen(!open)`, `}`].join("\n")
    write(dir, "state.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "state.tsx", [finding("react/lost-updates", "state.tsx:2"), finding("react/lost-updates", "state.tsx:5")])
    expect(first.appliedCount).toBe(4)
    expect(content).toContain("setCount((prev) => prev + 1)")
    expect(content).toContain("setCount((prev) => prev - 2)")
    expect(content).toContain("setCount((prev) => prev * 3)")
    expect(content).toContain("setOpen((prev) => !prev)")
  })

  test("skips mismatched state names, functional updaters, self-referencing RHS, and await RHS", () => {
    const dir = makeDir()
    const src = [
      `const bad = async () => {`,
      `  setCount(other + 1)`,
      `  setCount((prev) => prev + 1)`,
      `  setCount(count + count)`,
      `  setCount(count + (await getDelta()))`,
      `}`,
    ].join("\n")
    write(dir, "skip-state.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "skip-state.tsx", [
      finding("react/lost-updates", "skip-state.tsx:2"),
      finding("react/lost-updates", "skip-state.tsx:3"),
      finding("react/lost-updates", "skip-state.tsx:4"),
      finding("react/lost-updates", "skip-state.tsx:5"),
    ])
    expect(first.appliedCount).toBe(0)
    expect(content).toBe(src)
  })
})

describe("Rule 3: security/noopener and jsx-audit/target-blank", () => {
  test("adds missing rel and merges missing tokens on string and literal JSX expressions without duplicating", () => {
    const dir = makeDir()
    const src = [
      `export const Links = ({ dynRel }: { dynRel: string }) => (`,
      `  <div>`,
      `    <a href="https://a.example" target="_blank">A</a>`,
      `    <a href="https://b.example" target="_blank" rel="external noopener">B</a>`,
      `    <a href="https://c.example" target={"_blank"} rel={'noreferrer'}>C</a>`,
      `    <a href="https://d.example" target="_blank" rel="noopener noreferrer">D</a>`,
      `    <a href="https://e.example" target="_blank" rel={dynRel}>E</a>`,
      `    <a`,
      `      href="https://f.example"`,
      `      target="_blank"`,
      `    >F</a>`,
      `  </div>`,
      `)`,
    ].join("\n")
    write(dir, "links.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "links.tsx", [
      finding("jsx-audit/target-blank", "links.tsx:3"),
      finding("security/noopener", "links.tsx:4"),
      finding("security/noopener", "links.tsx:5"),
      finding("security/noopener", "links.tsx:7"),
      finding("security/noopener", "links.tsx:10"),
    ])
    expect(first.appliedCount).toBe(4)
    expect(content).toContain(`<a href="https://a.example" target="_blank" rel="noopener noreferrer">A</a>`)
    expect(content).toContain(`rel="external noopener noreferrer"`)
    expect(content).toContain(`rel={'noreferrer noopener'}`)
    expect(content).toContain(`rel="noopener noreferrer"`)
    expect(content).toContain(`rel={dynRel}`)
  })
})

describe("Rule 4: react/async-unmount-race", () => {
  test("guards simple .then setter calls with active flag and cleanup", () => {
    const dir = makeDir()
    const src = [
      `export function User() {`,
      `  useEffect(() => {`,
      `    fetch("/api/user")`,
      `      .then((res) => res.json())`,
      `      .then((data) => {`,
      `        setUser(data)`,
      `        setLoaded(true)`,
      `      })`,
      `  }, [])`,
      `  return null`,
      `}`,
    ].join("\n")
    write(dir, "race.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "race.tsx", [finding("react/async-unmount-race", "race.tsx:6"), finding("react/async-unmount-race", "race.tsx:7")])
    expect(first.appliedCount).toBe(4)
    expect(content.match(/let active = true;/g)).toHaveLength(1)
    expect(content.match(/return \(\) => \{ active = false; \};/g)).toHaveLength(1)
    expect(content).toContain("if (active) { setUser(data) }")
    expect(content).toContain("if (active) { setLoaded(true) }")
  })

  test("guards concise .then arrow setter", () => {
    const dir = makeDir()
    const src = [`useEffect(() => {`, `  load().then((data) => setData(data))`, `}, [])`].join("\n")
    write(dir, "race-concise.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "race-concise.tsx", [finding("react/async-unmount-race", "race-concise.tsx:2")])
    expect(first.appliedCount).toBe(3)
    expect(content).toContain("let active = true;")
    expect(content).toContain("{ if (active) { setData(data); } }")
    expect(content).toContain("return () => { active = false; };")
  })

  test("skips effects that already have cleanup, AbortController, or complex control flow", () => {
    const dir = makeDir()
    const src = [
      `useEffect(() => {`,
      `  const ctrl = new AbortController()`,
      `  fetch("/a", { signal: ctrl.signal }).then((d) => setA(d))`,
      `}, [])`,
      `useEffect(() => {`,
      `  load().then((d) => setB(d))`,
      `  return () => {}`,
      `}, [])`,
      `useEffect(() => {`,
      `  try { load().then((d) => setC(d)) } catch {}`,
      `}, [])`,
    ].join("\n")
    write(dir, "skip-race.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "skip-race.tsx", [
      finding("react/async-unmount-race", "skip-race.tsx:3"),
      finding("react/async-unmount-race", "skip-race.tsx:6"),
      finding("react/async-unmount-race", "skip-race.tsx:10"),
    ])
    expect(first.appliedCount).toBe(0)
    expect(content).toBe(src)
  })
})

describe("Rule 5: react/strict-mode-idempotency", () => {
  test("adds cleanup for bare setInterval, const setTimeout, and identifier addEventListener", () => {
    const dir = makeDir()
    const src = [
      `useEffect(() => {`,
      `  setInterval(tick, 1000)`,
      `}, [])`,
      `useEffect(() => {`,
      `  const id = setTimeout(ping, 500)`,
      `}, [])`,
      `useEffect(() => {`,
      `  window.addEventListener("resize", onResize, { capture: true })`,
      `}, [])`,
    ].join("\n")
    write(dir, "strict.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "strict.tsx", [
      finding("react/strict-mode-idempotency", "strict.tsx:2"),
      finding("react/strict-mode-idempotency", "strict.tsx:5"),
      finding("react/strict-mode-idempotency", "strict.tsx:8"),
    ])
    expect(first.appliedCount).toBe(4)
    expect(content).toContain("const timerId = setInterval(tick, 1000)")
    expect(content).toContain("return () => { clearInterval(timerId); };")
    expect(content).toContain("return () => { clearTimeout(id); };")
    expect(content).toContain('return () => { window.removeEventListener("resize", onResize, { capture: true }); };')
  })

  test("skips inline listeners, multiple resources, and existing cleanup", () => {
    const dir = makeDir()
    const src = [
      `useEffect(() => {`,
      `  window.addEventListener("resize", () => {})`,
      `}, [])`,
      `useEffect(() => {`,
      `  const a = setInterval(f, 100)`,
      `  const b = setTimeout(g, 200)`,
      `}, [])`,
      `useEffect(() => {`,
      `  const t = setTimeout(f, 100)`,
      `  return () => clearTimeout(t)`,
      `}, [])`,
    ].join("\n")
    write(dir, "skip-strict.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "skip-strict.tsx", [
      finding("react/strict-mode-idempotency", "skip-strict.tsx:2"),
      finding("react/strict-mode-idempotency", "skip-strict.tsx:5"),
      finding("react/strict-mode-idempotency", "skip-strict.tsx:9"),
    ])
    expect(first.appliedCount).toBe(0)
    expect(content).toBe(src)
  })
})

describe("Rule 6: core/postmessage-sandbox", () => {
  test("replaces startsWith/includes single origin literals with strict equality/inequality", () => {
    const dir = makeDir()
    const src = [
      `if (event.origin.startsWith("https://example.com")) handle(event.data)`,
      `if (!e.origin.includes('https://app.example.com:8443')) return`,
      `if (event.origin.startsWith("https://example.com/app")) return`,
      `if (event.origin.includes("example.com")) return`,
      `if (event.origin.startsWith("https://*.example.com")) return`,
    ].join("\n")
    write(dir, "origin.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "origin.ts", [
      finding("core/postmessage-sandbox", "origin.ts:1"),
      finding("core/postmessage-sandbox", "origin.ts:2"),
      finding("core/postmessage-sandbox", "origin.ts:3"),
      finding("core/postmessage-sandbox", "origin.ts:4"),
      finding("core/postmessage-sandbox", "origin.ts:5"),
    ])
    expect(first.appliedCount).toBe(2)
    expect(content).toContain(`if (event.origin === "https://example.com") handle(event.data)`)
    expect(content).toContain(`if (e.origin !== 'https://app.example.com:8443') return`)
    expect(content).toContain(`event.origin.startsWith("https://example.com/app")`)
    expect(content).toContain(`event.origin.includes("example.com")`)
    expect(content).toContain(`event.origin.startsWith("https://*.example.com")`)
  })
})

describe("Rule 7: core/proto-clobber", () => {
  test("inserts continue in loops and return in void functions before unguarded bracket writes", () => {
    const dir = makeDir()
    const src = [
      `function copy(target: Record<string, unknown>, src: Record<string, unknown>) {`,
      `  for (const key of Object.keys(src)) {`,
      `    target[key] = src[key]`,
      `  }`,
      `}`,
      `function setOne(target: Record<string, unknown>, k: string, v: unknown) {`,
      `  target[k] = v`,
      `}`,
    ].join("\n")
    write(dir, "proto.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "proto.ts", [finding("core/proto-clobber", "proto.ts:3"), finding("core/proto-clobber", "proto.ts:7")])
    expect(first.appliedCount).toBe(2)
    expect(content).toContain(`if (key === "__proto__" || key === "constructor" || key === "prototype") continue;`)
    expect(content).toContain(`if (k === "__proto__" || k === "constructor" || k === "prototype") return;`)
  })

  test("skips already-guarded writes and functions with non-void return types", () => {
    const dir = makeDir()
    const src = [
      `function alreadyGuarded(target: Record<string, unknown>, key: string, val: unknown) {`,
      `  if (key === "__proto__" || key === "constructor" || key === "prototype") return;`,
      `  target[key] = val`,
      `}`,
      `function returnsVal(target: Record<string, unknown>, key: string, val: unknown): string {`,
      `  target[key] = val`,
      `  return key`,
      `}`,
    ].join("\n")
    write(dir, "skip-proto.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "skip-proto.ts", [finding("core/proto-clobber", "skip-proto.ts:3"), finding("core/proto-clobber", "skip-proto.ts:6")])
    expect(first.appliedCount).toBe(0)
    expect(content).toBe(src)
  })
})

describe("Rule 8: deep/systems/financial-negative-total", () => {
  test("wraps simple subtraction returns in pricing functions with Math.max(0, ...)", () => {
    const dir = makeDir()
    const src = [
      `export function computeTotal(price: number, discount: number): number {`,
      `  return price - discount`,
      `}`,
      `export const calcPrice = (subtotal: number, coupon: number) => subtotal - coupon`,
      `export function alreadyClampedTotal(price: number, discount: number): number {`,
      `  return Math.max(0, price - discount)`,
      `}`,
      `export function complexTotal(price: number, discount: number): number {`,
      `  return applyTax(price - discount)`,
      `}`,
    ].join("\n")
    write(dir, "pricing.ts", src)
    const { first, content } = runAndCheckIdempotent(dir, "pricing.ts", [
      finding("deep/systems/financial-negative-total", "pricing.ts:1"),
      finding("deep/systems/financial-negative-total", "pricing.ts:4"),
      finding("deep/systems/financial-negative-total", "pricing.ts:5"),
      finding("deep/systems/financial-negative-total", "pricing.ts:8"),
    ])
    expect(first.appliedCount).toBe(2)
    expect(content).toContain(`return Math.max(0, price - discount)`)
    expect(content).toContain(`=> Math.max(0, subtotal - coupon)`)
    expect(content).toContain(`return applyTax(price - discount)`)
  })
})

describe("Rule 9: safe JSX button type fix", () => {
  test('adds type="button" outside <form> and skips buttons inside <form>, with type, form attr, or spread', () => {
    const dir = makeDir()
    const src = [
      `export const Actions = (props: Record<string, unknown>) => (`,
      `  <div>`,
      `    <button onClick={save}>Save</button>`,
      `    <button type="submit">Send</button>`,
      `    <button form="ext-form">External</button>`,
      `    <button {...props}>Spread</button>`,
      `    <form>`,
      `      <button>Submit</button>`,
      `    </form>`,
      `  </div>`,
      `)`,
    ].join("\n")
    write(dir, "buttons.tsx", src)
    const { first, content } = runAndCheckIdempotent(dir, "buttons.tsx", [
      finding("a11y/button-type", "buttons.tsx:3"),
      finding("a11y/button-type", "buttons.tsx:4"),
      finding("a11y/button-type", "buttons.tsx:5"),
      finding("a11y/button-type", "buttons.tsx:6"),
      finding("a11y/button-type", "buttons.tsx:8"),
    ])
    expect(first.appliedCount).toBe(1)
    expect(content).toContain(`<button type="button" onClick={save}>Save</button>`)
    expect(content).toContain(`<button>Submit</button>`)
  })
})

describe("regression fixes (BUG-003, BUG-011)", () => {
  test("proto-clobber autofix skips unbraced branches and functions returning a value", () => {
    const dir = makeDir()
    const src = [
      `export function assignUnbraced(obj: Record<string, number>, key: string, cond: boolean) {`,
      `  if (cond) obj[key] = 1`,
      `}`,
      `export function assignWithValueReturn(obj: Record<string, number>, key: string) {`,
      `  obj[key] = 1`,
      `  return obj`,
      `}`,
    ].join("\n")
    write(dir, "proto-edge.ts", src)
    const res = applyAutofixes([finding("core/proto-clobber", "proto-edge.ts:2"), finding("core/proto-clobber", "proto-edge.ts:5")], { baseDir: dir })
    expect(res.appliedCount).toBe(0)
    expect(readFileSync(join(dir, "proto-edge.ts"), "utf8")).toBe(src)
  })

  test("does not run fixAllTargetBlank when fileFindings lack target-blank codes", () => {
    const dir = makeDir()
    const src = `export const View = () => <a href="https://example.com" target="_blank">Link</a>\n`
    write(dir, "view.tsx", src)
    const res = applyAutofixes([finding("a11y/button-type", "view.tsx:1")], { baseDir: dir })
    expect(res.appliedCount).toBe(0)
    expect(readFileSync(join(dir, "view.tsx"), "utf8")).toBe(src)
  })
})
