import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const nonNull = "ts/unsafe-non-null-assertion"
const options = { enabledRuleIds: new Set([nonNull]), smtTimeoutMs: 2000 }

test("models unshadowed react useMemo synchronously and confirms concrete non-null bug", async () => {
  const buggy = {
    path: "src/graph.ts",
    code: [
      'import { useMemo } from "react";',
      "type Item = { id: string };",
      "type Opts = { flat: boolean };",
      "function traverse(limit: number, roots: Item[]) {",
      "  const stack = [...roots];",
      "  let seen = 0;",
      "  while (seen < limit && stack.length > 0) {",
      "    const cur = stack.shift()!;",
      "    if (cur!.id) seen++;",
      "  }",
      "  return seen;",
      "}",
      "export function useGraph(items: Item[], limit: number, opts: Opts, rootId?: string) {",
      "  const table = useMemo(() => {",
      "    const map: Record<string, Item> = {};",
      "    return map;",
      "  }, [items]);",
      "  return useMemo(() => {",
      "    if (items.length <= limit) return items;",
      "    if (opts.flat) return items;",
      "    const roots = rootId ? [table[rootId]] : items;",
      "    return traverse(limit, roots);",
      "  }, [items, table, limit, opts.flat, rootId]);",
      "}",
    ].join("\n"),
  }
  const res = await runAutoProofs([buggy], options)
  const err = res.findings.find((f) => f.location === "src/graph.ts:9" && f.code === nonNull)
  expect(err?.severity).toBe("error")
  expect(err?.level).toBe("smt-proved")
  expect(err?.counterexample).toContain("value is undefined = true")

  // Safe paired variant: guard `if (!cur) continue;` before `cur!.id`
  const safe = {
    path: "src/graph-safe.ts",
    code: buggy.code.replace("if (cur!.id) seen++;", "if (!cur) continue; if (cur!.id) seen++;"),
  }
  const safeRes = await runAutoProofs([safe], options)
  expect(safeRes.findings.filter((f) => f.location === "src/graph-safe.ts:9" && f.severity === "error")).toEqual([])
})

test("models default/namespace React.useMemo and aliased import identically", async () => {
  const ns = {
    path: "src/ns.ts",
    code: [
      'import * as R from "react";',
      "type Box = { v: string };",
      "function readFirst(xs: Box[]) {",
      "  const head = xs.shift()!;",
      "  return head!.v;",
      "}",
      "export function usePick(flag: boolean) {",
      "  return R.useMemo(() => {",
      "    const map: Record<string, Box> = {};",
      "    return flag ? readFirst([map['missing']]) : '';",
      "  }, [flag]);",
      "}",
    ].join("\n"),
  }
  const res = await runAutoProofs([ns], options)
  const err = res.findings.find((f) => f.location === "src/ns.ts:5" && f.code === nonNull)
  expect(err?.severity).toBe("error")
  expect(err?.level).toBe("smt-proved")
})

test("models react useCallback returning the callback without prematurely invoking it", async () => {
  const src = {
    path: "src/cb.ts",
    code: [
      'import { useCallback } from "react";',
      "export function useHandler(x: { a: string } | null) {",
      "  return useCallback(() => {",
      "    if (!x) return '';",
      "    return x!.a;",
      "  }, [x]);",
      "}",
    ].join("\n"),
  }
  const res = await runAutoProofs([src], options)
  expect(res.findings.filter((f) => f.severity === "error")).toEqual([])
})

test("does not treat a shadowed local useMemo or custom non-react import as React useMemo", async () => {
  const shadowed = {
    path: "src/shadow.ts",
    code: [
      "function useMemo<T>(fn: () => T, _deps: unknown[]): T | undefined { return undefined; }",
      "export function f(x: { a: string } | undefined) {",
      "  return useMemo(() => x!.a, []);",
      "}",
    ].join("\n"),
  }
  const res = await runAutoProofs([shadowed], options)
  expect(res.findings.filter((f) => f.location === "src/shadow.ts:3" && f.severity === "error")).toEqual([])

  const otherPkg = {
    path: "src/other.ts",
    code: ['import { useMemo } from "not-react";', "export function f(x: { a: string } | undefined) {", "  return useMemo(() => x!.a, []);", "}"].join("\n"),
  }
  const otherRes = await runAutoProofs([otherPkg], options)
  expect(otherRes.findings.filter((f) => f.location === "src/other.ts:3" && f.severity === "error")).toEqual([])
})
