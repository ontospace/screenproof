import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const path = "key-handler.ts"
const verify = (code: string) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set(["ts/non-termination"]) })

const code = `export function register({ props }: { props?: { key?: (n: number) => void } }) {
  function key(n: number) {
    const { key } = props || {}
    key?.(n)
  }
  return key
}`

test("a CFG bound on callback dispatch keeps re-entry open, even with a guarded alias", async () => {
  for (const source of [code, code.replace("{ key } =", "{ key: apply } =").replace("key?.", "if (apply) apply"), code.replace("key?.(n)", "const alias=key; alias?.(n)")]) {
    const result = await verify(source)
    const claim = result.proved.find((p) => p.subject === path + ":4" && p.ruleId === "ts/non-termination")
    expect(claim?.level).toBe("static-ir-proved")
    expect(claim?.property).toContain("one dispatch per activation")
    expect(claim?.property).toContain("props.key")
    expect(claim?.property).toContain("inherited")
    expect(claim?.detail).toContain("fixed point")
    expect(claim?.detail).toContain("re-entry open")
    expect(claim?.detail).not.toContain("Exact JavaScript evaluation")
    expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":4", severity: "inconclusive", message: expect.stringContaining("re-entry") }))
    expect(result.findings.some((f) => f.severity === "error")).toBe(false)
  }
})

test("a caller can supply the active function itself and repeat its frame", async () => {
  const result = await verify(`function dispatch(p: {next: (p: any) => void}) {
  const {next}=p
  next(p)
}
export function run(){dispatch({next:dispatch})}`)
  expect(result.findings).toContainEqual(
    expect.objectContaining({ location: path + ":3", code: "ts/non-termination", severity: "error", counterexample: expect.stringContaining("dispatch -> dispatch") })
  )
  expect(result.proved.some((p) => p.subject === path + ":3")).toBe(false)
})

test("one iteration or one call is not a global dispatch bound", async () => {
  const result = await verify(code.replace("key?.(n)", "for (let j=0;j<2;j++) key?.(n)"))
  expect(result.proved.some((p) => p.property.includes("dispatch per activation"))).toBe(false)
  expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":4", severity: "inconclusive", message: expect.stringContaining("repeat") }))
})

test("an actual recursive call, a default expression and mutable aliases cannot obtain the bound", async () => {
  const self = await verify(`export function key(n: number) {
    const args = { n }
    return key?.(n)
  }`)
  expect(self.findings).toContainEqual(
    expect.objectContaining({ location: path + ":1", code: "ts/non-termination", severity: "error", counterexample: expect.stringContaining("key -> key") })
  )
  for (const source of [
    code.replace("{ key } = props || {}", "{ key: apply = key } = props || {}").replace("key?.", "apply?."),
    code.replace("const { key } = props || {}", "let { key: apply } = props || {}; apply = key").replace("key?.", "apply?."),
    code.replace("const { key } = props || {}", "let { key: apply } = props || {}; ({key:apply}={key})").replace("key?.", "apply?."),
    code.replace("const { key } = props || {}", "let { key: apply } = props || {}; ({apply}={apply:key})").replace("key?.", "apply?."),
    code.replace("const { key } = props || {}", "const { key: apply } = {key}").replace("key?.", "apply?."),
  ])
    expect((await verify(source)).proved.some((p) => p.subject === path + ":4")).toBe(false)
})

test("a record stored in an enclosing cell is visible to the next activation", async () => {
  const result = await verify(`let saved: {n:number} | undefined
export function key(n:number) {
  const args={n}
  if(saved)return saved.n
  saved=args
  return key(n)
}`)
  expect(result.findings.some((f) => f.severity === "error")).toBe(false)
})
test("two callbacks from one declaration can have different captures", async () => {
  const result = await verify(`function register(props: {next?: (n:number)=>void}) {
    function handler(n:number) {
      const {next}=props
      next?.(n)
    }
    return handler
  }
  export function run(){ register({next:register({})})(5) }`)
  expect(result.findings.some((f) => f.severity === "error")).toBe(false)
  expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":4", severity: "inconclusive" }))
})
