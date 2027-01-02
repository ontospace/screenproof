import { expect, test } from "bun:test"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"
const rule = "core/hydration-proof"

test("the project reports each unsupported external render separately from proven hydration drift", async () => {
  const files = new Map([
    ["src/Badge.tsx", 'import {formatLabel} from "./helpers"; export function Badge({id}:{id:string}){return <span>{formatLabel(id)}</span>}'],
    ["src/Clock.tsx", "export function Clock(){return <b>{Date.now()}</b>}"],
    ["src/Static.tsx", "export function Static(){return <span>Always same</span>}"],
  ])
  const report = await runFormalVerifiers({
    project: { rootDir: "/tmp/render-coverage", files: [...files.keys()], capabilities: { ssr: true }, readFile: (path) => files.get(path) },
    enabledRuleIds: new Set([rule]),
    skipSmt: false,
  })
  const gaps = report.findings.filter((f) => f.location?.startsWith("src/Badge.tsx:"))
  expect(gaps.length).toBeGreaterThan(0)
  expect(gaps.every((f) => f.severity === "inconclusive" && f.code === rule && f.level === "unverified")).toBe(true)
  expect(new Set(gaps.map((f) => f.message)).size).toBe(gaps.length)
  expect(report.findings).toContainEqual(expect.objectContaining({ severity: "error", code: rule, level: "smt-proved", location: "src/Clock.tsx:1" }))
  expect(report.proved).toContainEqual(expect.objectContaining({ ruleId: rule, subject: "src/Static.tsx:Static" }))
  expect(report.proved.some((c) => c.subject === "src/Badge.tsx:Badge")).toBe(false)
})
