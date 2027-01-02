// Deep concurrency event-loop tests: dominating mount guards and JsThrow containment.
import { describe, expect, test } from "bun:test"
import { verifyConcurrencyDeep, verifyEventLoop } from "../src/verify/deep/concurrency/index"

describe("deep/concurrency/event-loop mount guards and JsThrow containment", () => {
  test("skips IME check when an enclosing early-return guard unmounts the textarea without crashing", async () => {
    const guarded = `
      import { useState } from "react"
      export function CommentBox() {
        const [comment, setComment] = useState<{ value: string } | null>(null)
        const renderComment = () => {
          if (!comment) {
            return null
          }
          return (
            <textarea
              value={comment.value}
              onChange={(event) => setComment({ ...comment, value: event.target.value })}
            />
          )
        }
        return <div>{renderComment()}</div>
      }
    `
    const res = await verifyConcurrencyDeep(guarded, { fileName: "CommentBox.tsx" })
    expect(res.findings.filter((f) => f.code === "ime-uncomposition-guarded-input")).toHaveLength(0)
    expect(res.incomplete).toHaveLength(0)
    expect(res.proved.filter((p) => p.ruleId === "deep/concurrency/ime-uncomposition-guarded-input")).toHaveLength(0)
  })

  test("does not treat an invalidated early-return guard as unmounting and reports TypeError as inconclusive", async () => {
    const invalidated = `
      import { useState } from "react"
      export function BrokenGuard() {
        const [comment] = useState<{ value: string } | null>(null)
        let active: { value: string } | null = comment
        const renderComment = () => {
          if (!active) {
            return null
          }
          active = null
          return <textarea value={active.value} onChange={() => {}} />
        }
        return <div>{renderComment()}</div>
      }
    `
    const res = await verifyEventLoop(invalidated, { fileName: "BrokenGuard.tsx" })
    expect(res.ok).toBe(false)
    expect(res.incomplete.some((f) => f.code === "deep/concurrency/ime-uncomposition-guarded-input" && f.message.includes("TypeError"))).toBe(true)
    expect(res.proved.filter((p) => p.ruleId === "deep/concurrency/ime-uncomposition-guarded-input")).toHaveLength(0)
  })

  test("converts uncaught TypeError in controlled value and disabled prop into inconclusive instead of crashing", async () => {
    const throwingValue = `
      import { useState } from "react"
      export function ThrowingInput() {
        const [item] = useState<{ text: string } | null>(null)
        return <input value={item.text} onChange={() => {}} />
      }
    `
    const valueRes = await verifyEventLoop(throwingValue, { fileName: "ThrowingInput.tsx" })
    expect(valueRes.ok).toBe(false)
    expect(valueRes.incomplete.some((f) => f.code === "deep/concurrency/ime-uncomposition-guarded-input" && f.message.includes("TypeError"))).toBe(true)
    expect(valueRes.proved.filter((p) => p.ruleId === "deep/concurrency/ime-uncomposition-guarded-input")).toHaveLength(0)

    const throwingDisabled = `
      import { useState } from "react"
      export function ThrowingSubmit() {
        const [cfg] = useState<{ locked: boolean } | null>(null)
        const submit = async () => {
          await fetch("/api/save", { method: "POST" })
        }
        return <button disabled={cfg.locked} onClick={submit}>Save</button>
      }
    `
    const disabledRes = await verifyEventLoop(throwingDisabled, { fileName: "ThrowingSubmit.tsx" })
    expect(disabledRes.ok).toBe(false)
    expect(disabledRes.incomplete.some((f) => f.code === "deep/concurrency/double-submit-before-commit" && f.message.includes("TypeError"))).toBe(true)
    expect(disabledRes.proved.filter((p) => p.ruleId === "deep/concurrency/double-submit-before-commit")).toHaveLength(0)
  })

  test("still catches unguarded IME composition transformation when the input is mounted", async () => {
    const buggy = `
      import { useState } from "react"
      export function UpperInput() {
        const [text, setText] = useState("")
        return <input value={text} onChange={(e) => setText(e.target.value.toUpperCase())} />
      }
    `
    const res = await verifyEventLoop(buggy, { fileName: "UpperInput.tsx" })
    const hits = res.findings.filter((f) => f.code === "ime-uncomposition-guarded-input" && f.severity === "error")
    expect(hits.length).toBeGreaterThanOrEqual(1)
    expect(hits[0]?.level).toBe("bounded-model-checked")
  })
})
