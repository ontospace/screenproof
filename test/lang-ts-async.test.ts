import { afterAll, expect, test } from "bun:test"
import { everyAsync, filterAsync, findAsync, flatMapAsync, forEachAsync, forEachChildAsync, mapAsync, reduceAsync, someAsync } from "../src/lang/ts/async"
import { closeCompiler, parseSources } from "../src/lang/ts/client"

afterAll(closeCompiler)
const slowFirst = async (n: number): Promise<number> => {
  await Bun.sleep(n === 1 ? 5 : 0)
  return n
}

test("callbacks run one after the other, in order", async () => {
  const log: string[] = []
  const step = async (n: number): Promise<number> => {
    log.push(`start ${n}`)
    await slowFirst(n)
    log.push(`end ${n}`)
    return n * 2
  }
  expect(await mapAsync([1, 2], step)).toEqual([2, 4])
  await forEachAsync(new Set([1, 2]), step)
  const round = ["start 1", "end 1", "start 2", "end 2"]
  expect(log).toEqual([...round, ...round])
})

test("a false promise counts as false, and searches stop at the first match", async () => {
  const seen: number[] = []
  const above = (limit: number) => async (n: number) => {
    seen.push(n)
    return (await slowFirst(n)) > limit
  }
  expect(await filterAsync([1, 2, 3], above(1))).toEqual([2, 3])
  seen.length = 0
  expect(await someAsync([1, 2, 3], above(1))).toBe(true)
  expect(seen).toEqual([1, 2])
  seen.length = 0
  expect(await everyAsync([1, 2, 3], above(1))).toBe(false)
  expect(seen).toEqual([1])
  expect(await someAsync([1, 2], above(5))).toBe(false)
  expect(await everyAsync([], above(5))).toBe(true)
  expect(await findAsync([1, 2, 3], above(1))).toBe(2)
  expect(await flatMapAsync([1, 2], async (n) => [n, n])).toEqual([1, 1, 2, 2])
  expect(await reduceAsync([1, 2, 3], async (sum, n) => sum + (await slowFirst(n)), 0)).toBe(6)
})

test("forEachChildAsync visits every child until a truthy result", async () => {
  const file = (await parseSources([{ path: "/a.ts", code: "a; b; c" }])).get("/a.ts")!
  const seen: string[] = []
  const visit = (stop: string) => async (node: { getText(): string }) => {
    seen.push(node.getText())
    return node.getText().startsWith(stop)
  }
  expect(await forEachChildAsync(file, visit("b"))).toBe(true)
  expect(seen.map((text) => text[0])).toEqual(["a", "b"])
  seen.length = 0
  expect(await forEachChildAsync(file, visit("none"))).toBeUndefined()
  expect(seen.slice(0, 3).map((text) => text[0])).toEqual(["a", "b", "c"])
})
