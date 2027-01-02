import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const path = "src/entry.ts"
const analyze = async (dep: string, expr: string, link = 'import { rate } from "./dep"') =>
  runAutoProofs(
    [
      { path: "src/dep.ts", code: dep },
      {
        path,
        code: `${link}
export function price(){return 1 / ${expr}}`,
      },
    ],
    { onlyFiles: new Set([path]), enabledRuleIds: new Set(["ts/div-by-zero"]) }
  )

const replay = async (source: string) => {
  const js = new Bun.Transpiler({ loader: "ts" }).transformSync(source)
  const data = await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)
  const get = () => 1 / (typeof data.rate === "number" ? data.rate : data.rate.value)
  expect(get()).toBe(0.5)
  new data.Dial().set()
  return get()
}

test("a prior call to an imported class can reach a mutable live binding through an unexported helper", async () => {
  for (const n of [0, 4]) {
    const dep = `export let rate=2
function update(){rate=${n}}
export class Dial {set(){update()}}
export class Unrelated {rate=0; set(){this.rate++}}`
    const result = await analyze(dep, "rate")
    expect(await replay(dep)).toBe(n ? 0.25 : Infinity)
    if (n) {
      expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: "ts/div-by-zero", subject: path + ":2", level: "static-ir-proved" }))
      expect(result.findings).toEqual([])
    } else {
      expect(result.findings).toContainEqual(expect.objectContaining({ code: "ts/div-by-zero", location: path + ":2", severity: "error", level: "static-ir-proved" }))
      expect(result.proved).toEqual([])
    }
  }
})

test("aliased containers, namespace accesses, and static initialization stay observable across files", async () => {
  const dep = `export const rate={value:2}
const alias={rate}
export class Dial {set(){alias.rate.value=0}}`
  expect(await replay(dep)).toBe(Infinity)
  for (const [expr, link] of [
    ["rate.value", undefined],
    ["live.rate.value", 'import * as live from "./dep"'],
  ] as const) {
    const result = await analyze(dep, expr, link)
    expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":2", severity: "error", level: "static-ir-proved" }))
    expect(result.proved).toEqual([])
  }
  const eager = await analyze(dep.replace("set()", "static"), "rate.value")
  expect(eager.findings).toContainEqual(expect.objectContaining({ location: path + ":2", severity: "error", level: "static-ir-proved" }))
})

test("overwriting a property does not revoke an alias retained by foreign code", async () => {
  const opaque = `declare function save(x:unknown):void
declare function resume():void`
  for (const saved of ["rate", "{rate}", "{value:3}"]) {
    const dep = `export const rate={value:3}
${opaque}
save(${saved})
rate.value=2
export class Dial {set(){resume()}}`
    const actual = dep.replace(
      opaque,
      `let held
function save(x){held=x.rate??x}
function resume(){held.value=0}`
    )
    const result = await analyze(dep, "rate.value")
    if (saved === "{value:3}") {
      expect(await replay(actual)).toBe(0.5)
      expect(result.proved).toContainEqual(expect.objectContaining({ subject: path + ":2", level: "static-ir-proved" }))
      expect(result.findings).toEqual([])
    } else {
      expect(await replay(actual)).toBe(Infinity)
      expect(result.proved).toEqual([])
      expect(result.findings).toContainEqual(expect.objectContaining({ code: "ts/div-by-zero", location: path + ":2", severity: "inconclusive" }))
    }
  }
})

for (const field of [false, true]) {
  test(`a later call needs a completed path to the ${field ? "private field" : "module binding"} write`, async () => {
    const slot = field ? "this.#rate" : "rate"
    const body = (prelude: string) => `${prelude}
${field ? "" : "export let rate=2;"}export class Dial {
  ${field ? "#rate=2" : ""}
  reset() { before(); ${slot}=0 }
  price() { return 1 / ${slot} }
}`
    const expected = field ? path + ":5" : path + ":2"
    for (const [outcome, prelude] of [
      ["returns", "function before(){}"],
      ["throws", "function before(){ throw new Error('stopped') }"],
      ["opaque", "declare function before():void"],
    ] as const) {
      const source = body(prelude)
      const result = field ? await runAutoProofs([{ path, code: source }], { enabledRuleIds: new Set(["ts/div-by-zero"]) }) : await analyze(source, "rate")
      if (outcome === "opaque") {
        expect(result.findings).toEqual([
          expect.objectContaining({ location: expected, code: "ts/div-by-zero", severity: "inconclusive", message: expect.stringContaining("without a reachable replay") }),
        ])
        expect(result.proved).toEqual([])
        continue
      }
      const js = new Bun.Transpiler({ loader: "ts" }).transformSync(source)
      const { Dial } = await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)
      const dial = new Dial()
      expect(dial.price()).toBe(0.5)
      if (outcome === "returns") {
        dial.reset()
        expect(dial.price()).toBe(Infinity)
        expect(result.findings).toEqual([
          expect.objectContaining({
            location: expected,
            code: "ts/div-by-zero",
            severity: "error",
            level: "static-ir-proved",
            counterexample: expect.stringContaining("caller previously called reset"),
          }),
        ])
        expect(result.proved).toEqual([])
      } else {
        expect(() => dial.reset()).toThrow("stopped")
        expect(dial.price()).toBe(0.5)
        expect(result.findings).toEqual([])
        expect(result.proved).toEqual([expect.objectContaining({ subject: expected, ruleId: "ts/div-by-zero", level: "static-ir-proved" })])
      }
    }
  })
}

test("a later public write into an escaped record changes the alias closure", async () => {
  const save = "declare function save(x:unknown):void"
  for (const item of ["rate", "{nested:rate}", "{value:2}"]) {
    const source = `export const rate={value:3}
const holder:{x?:unknown}={}
${save}
save(holder)
rate.value=2
export class Dial { set() { holder.x=${item} } }`
    const result = await analyze(source, "rate.value")
    const actual = source.replace(save, "let held; function save(x){held=x} export function resume(){(held.x.nested ?? held.x).value=0}")
    const js = new Bun.Transpiler({ loader: "ts" }).transformSync(actual)
    const app = await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)
    new app.Dial().set()
    expect(app.rate.value).toBe(2)
    app.resume()
    if (item === "{value:2}") {
      expect(1 / app.rate.value).toBe(0.5)
      expect(result.findings).toEqual([])
      expect(result.proved).toEqual([expect.objectContaining({ subject: path + ":2", ruleId: "ts/div-by-zero", level: "static-ir-proved" })])
    } else {
      expect(1 / app.rate.value).toBe(Infinity)
      expect(result.proved).toEqual([])
      expect(result.findings).toEqual([expect.objectContaining({ location: path + ":2", code: "ts/div-by-zero", severity: "inconclusive" })])
    }
  }
})
