import { expect, test } from "bun:test"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"

const ruleId = "react/strict-mode-idempotency"
const app = `import * as React from "react";
import { make, type Channel } from "./channel";
const cache: { channel?: Channel } = {};
function readCache() {
  if (cache.channel) return { channel: cache.channel };
  cache.channel = make();
  return { channel: cache.channel };
}
export function Open({ channel, receive }: { channel: Channel; receive: () => void }) {
  React.useLayoutEffect(() => channel.track(receive), [channel, receive]);
  return null;
}
export function Memo({ flags }: { flags: { ready: boolean } }) {
  const { channel } = React.useMemo(() => readCache(), []);
  React.useLayoutEffect(() => {
    if (flags.ready) return;
    let stop: () => void = () => {};
    stop = channel.track(() => { void stop; });
    return stop;
  }, [channel, flags.ready]);
  return null;
}
`

const run = async (remove: string, skipSmt = false) => {
  const channel = `export interface Channel { track(receive: () => void): () => void }
declare function external(callback: () => void): void;
export function make(): Channel {
  const subscribers = new Set<() => void>();
  function track(receive: () => void) {
    subscribers.add(receive);
    return () => { ${remove}; };
  }
  return { track };
}
`
  const files = new Map([
    ["screen.tsx", app],
    ["channel.ts", channel],
  ])
  return runFormalVerifiers({
    project: { rootDir: ".", files: [...files.keys()], readFile: (path) => files.get(path) },
    enabledRuleIds: new Set([ruleId]),
    onlyFiles: new Set(["screen.tsx"]),
    timeoutMs: 30_000,
    skipSmt,
  })
}

test("replays source factory closures for typed inputs and memoized cache origins", async () => {
  const good = await run("const cleanupSet = subscribers; cleanupSet.delete(receive)")
  for (const line of [10, 18])
    expect(good.proved).toContainEqual(
      expect.objectContaining({
        ruleId,
        file: "screen.tsx",
        subject: "screen.tsx:" + line + " with channel.ts:5",
        line,
        level: "smt-proved",
        receipts: expect.arrayContaining([expect.objectContaining({ engine: "bayleaf", projection: "holds" })]),
      })
    )
  expect(good.trustBoundary.some((row) => row.reason.includes("structurally compatible"))).toBe(true)
  expect(good.trustBoundary.some((row) => row.reason.includes("Cache reuse"))).toBe(true)

  const bad = await run("const cleanupSet = subscribers; cleanupSet.has(receive)")
  expect(bad.proved.filter((claim) => claim.subject.includes(" with "))).toHaveLength(0)
  expect(bad.findings).toContainEqual(
    expect.objectContaining({
      code: ruleId,
      location: "screen.tsx:10",
      level: "smt-proved",
      counterexample: expect.stringContaining("0 → 1 → 1 → 1 → 1"),
      receipt: expect.objectContaining({ engine: "bayleaf", projection: "violated" }),
    })
  )
  expect(bad.findings).toContainEqual(
    expect.objectContaining({
      code: ruleId,
      location: "screen.tsx:18",
      level: "smt-proved",
      counterexample: expect.stringContaining("0 → 1 → 1 → 2 → 2"),
      receipt: expect.objectContaining({ engine: "bayleaf", projection: "violated" }),
    })
  )

  const opaque = await run("external(receive)")
  expect(opaque.proved.filter((claim) => claim.subject.includes(" with "))).toHaveLength(0)
  expect(opaque.findings).toContainEqual(expect.objectContaining({ code: ruleId, location: "screen.tsx:10", level: "unverified", severity: "inconclusive" }))
  const skipped = await run("subscribers.delete(receive)", true)
  expect(skipped.proved.filter((claim) => claim.subject.includes(" with "))).toHaveLength(0)
}, 120_000)
