import { expect, test } from "bun:test"
import { createReceipt, formatReceiptMarkdown, formatReceiptText } from "../src/receipt"
import { formatReceiptOutput } from "../src/bin/format"
import { formatAgentReceiptOutput } from "../src/bin/agent-output"
import { verifyRenderCostBudget } from "../src/verify/render-cost"

test("list budgets stay next to solver claims and change the digest", async () => {
  const base = { name: "feed", virtualized: false, minItemHeight: 20, maxViewportHeight: 800, headerNodes: 0, perItemNodes: 1, maxDomNodes: 27 }
  const ok = await verifyRenderCostBudget({ ...base, maxListLength: 27 })
  const fail = await verifyRenderCostBudget({ ...base, maxListLength: 28 })
  expect(ok.proved).toHaveLength(1)
  expect(fail.findings).toHaveLength(1)
  expect(fail.proved).toHaveLength(0)
  const receipt = createReceipt({ target: "feed", proved: ok.proved })
  const claim = receipt.proved[0]!
  expect(claim.bounds).toEqual([{ dimension: "list length", min: 0, max: 27 }])
  const alternate = createReceipt({ target: "feed", proved: [{ ...claim, bounds: [{ dimension: "list length", min: 0, max: 26 }] }] })
  expect(alternate.digest).not.toBe(receipt.digest)
  for (const text of [
    await formatReceiptOutput(receipt, { format: "pretty", color: false }),
    await formatReceiptOutput(receipt, { format: "pretty", color: false, verbose: true }),
    await formatReceiptOutput(receipt, { format: "compact" }),
    formatReceiptText(receipt),
    formatReceiptMarkdown(receipt),
  ])
    expect(text).toContain("list length ≤ 27")
  expect(JSON.parse(await formatAgentReceiptOutput(receipt, 0)).boundedClaims[0].bounds).toEqual(claim.bounds)
})

test("discrete sample sizes do not imply coverage of intermediate lengths", () => {
  const receipt = createReceipt({
    target: "ui",
    proved: [{ subject: "feed", property: "layout", detail: "enumerated", level: "bounded-model-checked", bounds: [{ dimension: "items", values: [0, 1, 2, 3, 16] }] }],
  })
  expect(formatReceiptText(receipt)).toContain("items in {0, 1, 2, 3, 16}")
  expect(formatReceiptText(receipt)).not.toContain("≤ 16")
})
