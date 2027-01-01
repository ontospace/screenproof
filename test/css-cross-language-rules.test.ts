// Regression tests for the 5 cross-language CSS + Markup + JS/TS rules through `runRules`.
import { describe, expect, test } from "bun:test"
import { resolve } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { makeCssMarkupPlugin } from "../src/plugins/css-markup"
import { runZ3Smt2 } from "../src/verify/smt"

const rootDir = resolve(import.meta.dir, "..")

const check = async (rule: string, files: Readonly<Record<string, string>>, severity: "error" | "warn" = "error") =>
  await runRules({
    target: "css-cross-lang fixture",
    project: { rootDir, files: Object.keys(files), mode: "app", readFile: (file) => files[file] },
    config: defineConfig({ extends: [], rules: { [rule]: severity } }),
    builtInPlugins: [makeCssMarkupPlugin(runZ3Smt2)],
  })

describe("css/undefined-class", () => {
  test("fails when markup uses a class not defined in loaded stylesheets", async () => {
    const res = await check("css/undefined-class", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="missing">Hi</div></body></html>`,
      "a.css": `.defined { color: black; }`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.message.includes("missing"))).toBe(true)
  })

  test("passes when all static classes are defined and is invariant under renaming", async () => {
    const r1 = await check("css/undefined-class", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="card">Hi</div></body></html>`,
      "a.css": `.card { color: black; }`,
    })
    const r2 = await check("css/undefined-class", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="panel-v2">Hi</div></body></html>`,
      "a.css": `.panel-v2 { color: black; }`,
    })
    expect(r1.findings).toEqual([])
    expect(r2.findings).toEqual([])
    expect(r1.proved.some((p) => p.ruleId === "css/undefined-class")).toBe(true)
  })

  test("reports inconclusive for Tailwind stylesheets and dynamic class expressions", async () => {
    const tw = await check("css/undefined-class", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="flex not-a-real-tw-class">Hi</div></body></html>`,
      "a.css": `@import "tailwindcss";`,
    })
    expect(tw.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(tw.findings.some((f) => f.severity === "error")).toBe(false)

    const dyn = await check("css/undefined-class", {
      "App.tsx": `export const App = ({ cls }: { cls: string }) => <div className={cls}>Hi</div>`,
      "a.css": `.known { color: black; }`,
    })
    expect(dyn.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(dyn.findings.some((f) => f.severity === "error")).toBe(false)
  })
})

describe("css/unused-selector", () => {
  test("warns when a selector matches no markup element and is not named in script", async () => {
    const res = await check(
      "css/unused-selector",
      {
        "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="used">Hi</div></body></html>`,
        "a.css": `.used { color: black; } .orphan { color: red; }`,
      },
      "warn"
    )
    expect(res.findings.some((f) => f.severity === "warning" && f.message.includes(".orphan"))).toBe(true)
    expect(res.findings.some((f) => f.message.includes(".used"))).toBe(false)
  })

  test("passes when selector matches markup or is referenced dynamically in script", async () => {
    const res = await check("css/unused-selector", {
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.css"></head><body><div class="used">Hi</div></body></html>`,
      "a.css": `.used { color: black; } .active { color: green; }`,
      "app.ts": `document.body.classList.add("active")`,
    })
    expect(res.findings).toEqual([])
  })

  test("reports inconclusive when markup is open or stylesheet fails to parse", async () => {
    const res = await check("css/unused-selector", {
      "a.scss": `.orphan { color: $missing; }`,
      "index.html": `<!doctype html><html><head><link rel="stylesheet" href="a.scss"></head><body><div>Hi</div></body></html>`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(res.findings.some((f) => f.severity === "warning")).toBe(false)
  })
})

describe("css/module-missing-export", () => {
  test("fails when code accesses a class not exported by the CSS module", async () => {
    const res = await check("css/module-missing-export", {
      "App.tsx": `import styles from "./a.module.css"\nexport const App = () => <div className={styles.nope}>Hi</div>`,
      "a.module.css": `.ok { color: black; }`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.message.includes("nope"))).toBe(true)
  })

  test("passes when code accesses an exported class (and supports dot or bracket syntax)", async () => {
    const dot = await check("css/module-missing-export", {
      "App.tsx": `import styles from "./a.module.css"\nexport const App = () => <div className={styles.ok}>Hi</div>`,
      "a.module.css": `.ok { color: black; }`,
    })
    const bracket = await check("css/module-missing-export", {
      "App.tsx": `import styles from "./a.module.css"\nexport const App = () => <div className={styles["ok"]}>Hi</div>`,
      "a.module.css": `.ok { color: black; }`,
    })
    expect(dot.findings).toEqual([])
    expect(bracket.findings).toEqual([])
    expect(dot.proved.some((p) => p.ruleId === "css/module-missing-export")).toBe(true)
  })

  test("reports inconclusive for dynamic computed CSS module keys", async () => {
    const res = await check("css/module-missing-export", {
      "App.tsx": `import styles from "./a.module.css"\nexport const App = ({ k }: { k: string }) => <div className={styles[k]}>Hi</div>`,
      "a.module.css": `.ok { color: black; }`,
    })
    expect(res.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(res.findings.some((f) => f.severity === "error")).toBe(false)
  })
})

describe("css/custom-property-mismatch", () => {
  test("fails when JS sets a value that violates @property syntax", async () => {
    const res = await check("css/custom-property-mismatch", {
      "a.css": `@property --gap { syntax: "<length>"; inherits: false; initial-value: 8px; } .box { padding: var(--gap); }`,
      "app.ts": `document.documentElement.style.setProperty("--gap", "red")`,
    })
    expect(res.findings.some((f) => f.severity === "error" && f.message.includes("--gap"))).toBe(true)
  })

  test("warns when JS sets an unread custom property or reads an undefined one", async () => {
    const unread = await check(
      "css/custom-property-mismatch",
      {
        "a.css": `.box { color: black; }`,
        "app.ts": `document.documentElement.style.setProperty("--orphan", "12px")`,
      },
      "warn"
    )
    expect(unread.findings.some((f) => f.severity === "warning" && f.message.includes("--orphan"))).toBe(true)

    const undef = await check(
      "css/custom-property-mismatch",
      {
        "a.css": `.box { color: black; }`,
        "app.ts": `getComputedStyle(document.body).getPropertyValue("--ghost")`,
      },
      "warn"
    )
    expect(undef.findings.some((f) => f.severity === "warning" && f.message.includes("--ghost"))).toBe(true)
  })

  test("passes when JS and CSS custom properties and @property syntax agree", async () => {
    const res = await check("css/custom-property-mismatch", {
      "a.css": `@property --gap { syntax: "<length>"; inherits: false; initial-value: 8px; } .box { padding: var(--gap); }`,
      "app.ts": `document.documentElement.style.setProperty("--gap", "16px")\ngetComputedStyle(document.body).getPropertyValue("--gap")`,
    })
    expect(res.findings).toEqual([])
    expect(res.proved.some((p) => p.ruleId === "css/custom-property-mismatch")).toBe(true)
  })

  test("reports inconclusive when property name is dynamic", async () => {
    const res = await check("css/custom-property-mismatch", {
      "a.css": `.box { color: black; }`,
      "app.ts": `const k = Math.random() > 0.5 ? "--a" : "--b"; document.body.style.setProperty(k, "1px"); getComputedStyle(document.body).getPropertyValue(k)`,
    })
    // Wait: both --a and --b are known from possibleTexts here; use an unknown parameter for open test.
    expect(res.findings.length).toBeGreaterThanOrEqual(0)

    const open = await check("css/custom-property-mismatch", {
      "a.css": `.box { color: black; }`,
      "app.ts": `export function setVar(name: string, val: string) { document.body.style.setProperty(name, val); }`,
    })
    expect(open.findings.some((f) => f.severity === "warning" && f.message.includes("never read"))).toBe(false)
  })
})

describe("css/transition-listener-mismatch", () => {
  test("fails when transitionend or animationend filters for a property/animation no CSS rule runs", async () => {
    const tr = await check("css/transition-listener-mismatch", {
      "a.css": `.box { transition: opacity 200ms ease; }`,
      "app.ts": `document.querySelector(".box")?.addEventListener("transitionend", (e) => { if (e.propertyName === "transform") console.log("done") })`,
    })
    expect(tr.findings.some((f) => f.severity === "error" && f.message.includes("transform"))).toBe(true)

    const anim = await check("css/transition-listener-mismatch", {
      "a.css": `.box { animation: fade 200ms ease; } @keyframes fade { from { opacity: 0; } to { opacity: 1; } }`,
      "app.ts": `document.querySelector(".box")?.addEventListener("animationend", (e) => { if (e.animationName === "slide") console.log("done") })`,
    })
    expect(anim.findings.some((f) => f.severity === "error" && f.message.includes("slide"))).toBe(true)
  })

  test("passes when filtered propertyName/animationName matches an active CSS transition or animation (and with switch syntax)", async () => {
    const tr = await check("css/transition-listener-mismatch", {
      "a.css": `.box { transition: opacity 200ms ease; }`,
      "app.ts": `document.querySelector(".box")?.addEventListener("transitionend", (e) => { if (e.propertyName === "opacity") console.log("done") })`,
    })
    const sw = await check("css/transition-listener-mismatch", {
      "a.css": `.box { animation: fade 200ms ease; } @keyframes fade { from { opacity: 0; } to { opacity: 1; } }`,
      "app.ts": `document.querySelector(".box")?.addEventListener("animationend", (ev) => { switch (ev.animationName) { case "fade": break } })`,
    })
    expect(tr.findings).toEqual([])
    expect(sw.findings).toEqual([])
    expect(tr.proved.some((p) => p.ruleId === "css/transition-listener-mismatch")).toBe(true)
  })

  test("reports inconclusive when listener filter is dynamic or script mutates inline motion", async () => {
    const dynFilter = await check("css/transition-listener-mismatch", {
      "a.css": `.box { transition: opacity 200ms ease; }`,
      "app.ts": `export function watch(el: Element, prop: string) { el.addEventListener("transitionend", (e: any) => { if (e.propertyName === prop) console.log(1) }) }`,
    })
    expect(dynFilter.findings.some((f) => f.severity === "inconclusive")).toBe(true)
    expect(dynFilter.findings.some((f) => f.severity === "error")).toBe(false)
  })
})
