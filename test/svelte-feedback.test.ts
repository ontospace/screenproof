import { expect, test } from "bun:test"
import { svelteFrameworkPlugin } from "../src/frameworks/svelte/plugin"

const cycle = "svelte/effect-state-cycle"
const cleanup = "svelte/effect-missing-cleanup"
const verify = async (files: Record<string, string>, options: { skipSmt?: boolean; signal?: AbortSignal } = {}) => {
  const paths = Object.keys(files)
  return svelteFrameworkPlugin.verify({
    project: { rootDir: "/project", files: paths, readFile: (file) => files[file] },
    codeFiles: [],
    tsxFiles: [],
    allProjectPaths: paths,
    enabledRuleIds: new Set([cycle, cleanup]),
    ...options,
  })
}
const component = (lines: string[], template = "") => ['<script lang="ts">', ...lines, "</script>", template].join("\n")
const capture = (reset: boolean) =>
  component([
    'import {untrack} from "svelte";',
    "let {url,start}: {url:string|undefined;start?:()=>void}=$props()",
    "let cached:string|undefined=$state()",
    "$effect(()=>{",
    " if(url===undefined || cached!==undefined)return",
    " cached=url",
    " untrack(()=>start?.())",
    ...(reset ? [" cached=undefined"] : []),
    "})",
  ])
test("a one-shot prop copy settles while undoing the copy requeues the effect", async () => {
  const r = await verify({ "Capture.svelte": capture(false), "Rollback.svelte": capture(true) })
  expect(r.proved).toEqual([expect.objectContaining({ ruleId: cycle, subject: "svelte/RunesKernel", level: "smt-proved", property: expect.stringContaining("Capture.svelte:7") })])
  expect(r.findings).toEqual([
    expect.objectContaining({ code: cycle, location: "Rollback.svelte:5", level: "model-checked", severity: "error", counterexample: expect.stringContaining('url = "input"') }),
  ])
  const url = "input"
  let cached: string | undefined,
    starts = 0
  for (const expected of [1, 2]) {
    if (url !== undefined && cached === undefined) {
      cached = url
      starts++
      cached = undefined
    }
    expect([cached, starts]).toEqual([undefined, expected])
  }
})
test("a typed optional comparison uses the copied path and preserves NaN uncertainty", async () => {
  const page = component([
    'import type {Item} from "@example/records"',
    "type Cursor={current:Item}",
    "const {source}:{source:Cursor}=$props()",
    "let previous=$state<Cursor>()",
    "$effect(()=>{",
    " if(source.current.key===previous?.current.key)return",
    " previous=source",
    "})",
  ])
  const files = {
    "app/View.svelte": page,
    "app/package.json": JSON.stringify({ dependencies: { "@example/records": "workspace:*" } }),
    "lib/package.json": JSON.stringify({ name: "@example/records", types: "./build/index.d.ts" }),
    "lib/tsconfig.json": JSON.stringify({ compilerOptions: { rootDir: "src", outDir: "build", declaration: true } }),
    "lib/src/index.ts": 'export * from "./item.js"',
  }
  const good = await verify({ ...files, "lib/src/item.ts": "export interface Item { key: string }" })
  expect(good.proved).toEqual([expect.objectContaining({ ruleId: cycle, property: expect.stringContaining("app/View.svelte:8"), level: "model-checked" })])
  expect(good.findings).toEqual([])
  for (const r of [await verify(files), await verify({ ...files, "lib/src/item.ts": "export interface Item { key: number }" })]) {
    expect(r.proved).toEqual([])
    expect(r.findings).toEqual([expect.objectContaining({ code: cycle, location: "app/View.svelte:6", severity: "inconclusive" })])
  }
})
test("a bound native element and an aliased reactive record store changes in different locations", async () => {
  const file = (init: string, markup: string) => component(["let holder=" + init, "$effect(()=>{", " const target=holder", " if(target)target.hidden=!target.hidden", "})"], markup)
  const r = await verify({
    "Native.svelte": file("$state<HTMLElement>()", "<section bind:this={holder}></section>"),
    "Deep.svelte": file("$state({hidden:false})", ""),
    "Other.svelte": file("$state<HTMLElement>()", "<Widget bind:this={holder}/>"),
  })
  expect(r.proved).toEqual([
    expect.objectContaining({ ruleId: cycle, property: expect.stringContaining("Native.svelte:5"), detail: expect.stringContaining("native DOM"), level: "model-checked" }),
  ])
  expect(r.findings).toContainEqual(
    expect.objectContaining({
      code: cycle,
      location: "Deep.svelte:3",
      severity: "error",
      level: "model-checked",
      counterexample: expect.stringContaining("holder.hidden false → true"),
    })
  )
  expect(r.findings).toContainEqual(expect.objectContaining({ code: cycle, location: "Other.svelte:3", severity: "inconclusive" }))
  const holder = { hidden: false }
  const target = holder
  target.hidden = !target.hidden
  expect(holder.hidden).toBe(true)
  target.hidden = !target.hidden
  expect(holder.hidden).toBe(false)
})
test("the synchronous prefix of an async helper participates, later continuations start another turn", async () => {
  const page = (reset: string) =>
    component([
      'import {model} from "./model"',
      "let open=$state(true)",
      "$effect(()=>{",
      " if(model.busy || !open)return",
      " open=false",
      " void change()",
      "})",
      "const change=async()=>{" + reset + "}",
    ])
  const r = await verify({ "Later.svelte": page("await model.next();open=true"), "Now.svelte": page("open=true;await model.next()") })
  expect(r.proved).toEqual([
    expect.objectContaining({ ruleId: cycle, property: expect.stringContaining("Later.svelte:6"), detail: expect.stringContaining("later turn"), level: "model-checked" }),
  ])
  expect(r.findings).toEqual([expect.objectContaining({ code: cycle, location: "Now.svelte:4", severity: "inconclusive" })])
})
test("the same timer path is released only by its synchronous cleanup", async () => {
  const timer = (release: boolean) =>
    component([
      "let show=$state(false),hover=$state(false),button=$state(false)",
      "$effect(()=>{",
      " if(show && !hover && !button){",
      "   const id=setTimeout(()=>{if(!hover && !button)show=false},300)",
      ...(release ? ["   return ()=>clearTimeout(id)"] : []),
      " }",
      "})",
    ])
  const r = await verify({ "Leak.svelte": timer(false), "Released.svelte": timer(true) })
  expect(r.findings.filter((f) => f.code === cleanup)).toEqual([
    expect.objectContaining({
      location: "Leak.svelte:3",
      level: "smt-proved",
      severity: "warning",
      counterexample: expect.stringContaining("show = true, hover = false, button = false"),
    }),
  ])
  expect(r.proved.filter((p) => p.ruleId === cleanup)).toEqual([expect.objectContaining({ property: expect.stringContaining("Released.svelte:3"), level: "model-checked" })])
})
test("a skipped or interrupted engine cannot certify symbolic feedback", async () => {
  const files = { "Skipped.svelte": capture(false) }
  for (const options of [{ skipSmt: true }, { signal: AbortSignal.abort() }]) {
    const r = await verify(files, options)
    expect(r.proved).toEqual([])
    expect(r.findings).toEqual([expect.objectContaining({ location: "Skipped.svelte:5", severity: "inconclusive", code: cycle })])
  }
})
