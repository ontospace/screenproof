import { describe, expect, test } from "bun:test"
import { verifyFocusGraph } from "../src/check/focus"
import { extractFocusGraphs } from "../src/extract"
import { runRules } from "../src/index"
import { corePlugin } from "../src/plugins"

const ID = "core/focus-trap"
const verify = async (entries: Readonly<Record<string, string>>, maxStates = 500) =>
  runRules({
    project: { rootDir: ".", files: Object.keys(entries), readFile: (path) => entries[path] },
    target: "focus sources",
    config: { rules: { [ID]: "error" }, engines: { maxStates } },
    builtInPlugins: [corePlugin],
  })

const custom = (body: string, openerCondition = "true") => `
  import { useState as state, useRef as capture } from "react"
  export function Editor() {
    const [visible, change] = state(false)
    const start = capture<HTMLButtonElement>(null)
    const first = capture<HTMLInputElement>(null)
    const tail = capture<HTMLButtonElement>(null)
    const dismiss = () => { change(false); start.current?.focus() }
    const keys = (ev: KeyboardEvent) => {
      const { key: value, shiftKey: reverse } = ev
      ${body}
    }
    return <>
      {${openerCondition} && <button id="open" ref={start} onClick={() => change(true)}>Edit</button>}
      {visible && <div id="editor" role="dialog" aria-modal="true" onKeyDown={keys}>
        <input id="first" ref={first} autoFocus />
        <button id="last" ref={tail} onClick={dismiss}>Save</button>
      </div>}
      <button id="outside">Unrelated</button>
    </>
  }
`

const guard = `
  if (value === 'Escape') { dismiss(); return }
  if (value !== 'Tab') return
  if (reverse && document.activeElement === first.current) { ev.preventDefault(); tail.current?.focus() }
  if (!reverse && document.activeElement === tail.current) { ev.preventDefault(); first.current?.focus() }
`

const html = (attributes: string, children: string, later = "") => `
  import * as R from 'react'
  export const Settings = () => {
    const panel = R.useRef<HTMLDialogElement>(null)
    const other = R.useRef<HTMLButtonElement>(null)
    return <>
      <button id="launch" onClick={() => panel.current?.showModal()}>Settings</button>
      <dialog ref={panel} ${attributes}>
        <input id="name" autoFocus />
        ${children}
      </dialog>
      <button id="unrelated" ref={other}>Unrelated</button>
      ${later}
    </>
  }
`

const radix = (openProps = "", bodyProps = "", action = `<D.Close>Accept</D.Close>`) => `
  import * as D from '@radix-ui/react-dialog'
  export const Manage = () => <D.Root ${openProps}>
    <D.Trigger asChild><button id="launch">Manage</button></D.Trigger>
    <D.Portal><D.Content ${bodyProps}><input id="name" />${action}</D.Content></D.Portal>
  </D.Root>
`

const native = (handler: string) => `
  import { Modal as Sheet, Pressable as Action, Text as Caption } from 'react-native'
  import { useState } from 'react'
  export function App() {
    const [visible, change] = useState(false)
    return <>
      <Action onPress={() => change(true)}><Caption>Open</Caption></Action>
      <Sheet testID="account" visible={visible} onRequestClose={${handler}}><Caption>Account</Caption></Sheet>
    </>
  }
`

describe("source focus proof", () => {
  test("checks custom tab wrapping and a real dismissal path from the public rule entry", async () => {
    const source = custom(guard)
    const good = await verify({ "Good.tsx": source })
    expect(good.findings).toEqual([])
    const line = source.slice(0, source.indexOf('<div id="editor"')).split("\n").length
    expect(good.proved).toEqual([expect.objectContaining({ ruleId: ID, subject: `Good.tsx:${line}:19`, level: "model-checked" })])
    expect(good.proved[0]?.detail).toMatch(/obligations across \d+ reached states and \d+ transitions \(sp1-/)
    const [extracted] = await extractFocusGraphs({ filePath: "Good.tsx", source })
    const graph = extracted?.graph.lifecycle
    expect(graph?.steps.some((edge) => edge.action === "shift-tab" && graph.states[edge.from]?.focusLabel === "first" && graph.states[edge.to ?? -1]?.focusLabel === "last")).toBe(
      true
    )
    expect(graph?.steps.some((edge) => edge.action === "escape" && graph.states[edge.from]?.focusLabel === "last" && graph.states[edge.to ?? -1]?.focusLabel === "open")).toBe(true)
  })

  test("retains the reverse-tab witness when a same-shaped guard changes behavior", async () => {
    const receipt = await verify({ "Broken.tsx": custom(guard.replace("if (reverse &&", "if (!reverse &&")) })
    const leaks = receipt.findings.filter((f) => f.meta?.focusFinding === "focus-leaves-modal")
    expect(leaks).toHaveLength(1)
    expect(leaks[0]).toMatchObject({
      code: ID,
      location: expect.stringMatching(/^Broken\.tsx:\d+$/),
      severity: "error",
      level: "model-checked",
      message: expect.stringContaining("Shift+Tab"),
    })
    expect(JSON.parse(leaks[0]!.counterexample!)).toEqual([
      expect.objectContaining({ event: "mount Editor", focus: "document" }),
      expect.objectContaining({ event: "Click open", focus: "first" }),
      expect.objectContaining({ event: "Shift+Tab", focus: "open" }),
    ])
    expect(receipt.proved).toEqual([])
  })

  test("resolves renamed helpers and switch exits without using handler names", async () => {
    const source = custom(`switch (value) {
      case 'Escape': return dismiss()
      case 'Tab': break
      default: return
    }
    if (reverse && document.activeElement === first.current) { ev.preventDefault(); tail.current?.focus() }
    if (!reverse && document.activeElement === tail.current) { ev.preventDefault(); first.current?.focus() }
    `)
      .replaceAll("dismiss", "apply")
      .replaceAll("keys", "handle")
    const result = await verify({ "Renamed.tsx": source })
    expect(result.findings).toEqual([])
    expect(result.proved).toHaveLength(1)
  })

  test("an unrelated focus call, close-looking label and event prop cannot establish a close", async () => {
    const source = custom(guard.replace("if (value === 'Escape') { dismiss(); return }", `if (value === 'Escape') { console.log('Escape'); return }`))
      .replace("onClick={dismiss}", "onClick={() => { if (false) dismiss() }}")
      .replace("onKeyDown={keys}", "onKeyDown={keys} onCancel={dismiss} onClose={dismiss}")
      .replace(">Save</button>", ">Close</button>")
    const result = await verify({ "NoDismiss.tsx": source })
    expect(result.findings).toEqual([
      expect.objectContaining({ code: ID, level: "model-checked", severity: "error", meta: expect.objectContaining({ focusFinding: "focus-trap" }) }),
    ])
    expect(result.proved).toEqual([])
  })

  test("an unrelated focus call does not restore the captured opener", async () => {
    const source = custom(guard).replace("start.current?.focus()", "document.getElementById('outside')?.focus()")
    const result = await verify({ "WrongReturn.tsx": source })
    const returned = result.findings.find((f) => f.meta?.focusFinding === "invalid-return-target")
    expect(returned).toMatchObject({ code: ID, level: "model-checked", severity: "error" })
    expect(JSON.parse(returned!.counterexample!).at(-1)).toMatchObject({ event: "Escape", focus: "outside", active: [] })
    expect(result.proved).toEqual([])
  })

  test("unrendered candidates and a shadowed Modal name add no obligations", async () => {
    const source = `
      import { Modal } from 'react-native'
      export function App() {
        const Modal = () => <div>Generic container</div>
        if (false) return <div aria-modal="true" role="dialog"><button>Unreachable</button></div>
        const unused = <dialog open />
        return <>{false && <div role="alertdialog" />}<Modal /></>
      }
    `
    const result = await verify({ "Dead.tsx": source, "Unrelated.tsx": "export const Example = () => <button tabIndex={3}>Ordinary</button>" })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([])
  })

  test("uses HTML showModal, real cancel defaults, dialog submit and post-close effects", async () => {
    const safe = html(`closedby="none"`, `<form method="dialog"><button id="submit">Save</button></form>`)
    const result = await verify({ "NativeHtml.tsx": safe })
    expect(result.findings).toEqual([])
    expect(result.proved).toHaveLength(1)
    const [model] = await extractFocusGraphs({ filePath: "NativeHtml.tsx", source: safe })
    expect(
      model?.graph.lifecycle?.steps.some(
        (step) =>
          step.action === "activate" && model.graph.lifecycle?.states[step.from]?.focusLabel === "submit" && model.graph.lifecycle?.states[step.to ?? -1]?.focusLabel === "launch"
      )
    ).toBe(true)
    const blocked = await verify({ "Cancelled.tsx": html(`onCancel={(ev) => ev.preventDefault()}`, `<button disabled>Close</button>`) })
    expect(blocked.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) })])
    const wrongReturn = await verify({ "HtmlReturn.tsx": html(`onClose={() => other.current?.focus()}`, "") })
    expect(wrongReturn.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "invalid-return-target" }) })])
    expect(JSON.parse(wrongReturn.findings[0]!.counterexample!).at(-1)).toMatchObject({ event: "Escape", focus: "unrelated" })
  })

  test("does not claim browser-managed modal behavior for a declarative HTML open attribute", async () => {
    const result = await verify({ "Nonmodal.tsx": `export const Help = () => <><button>Outside</button><dialog open><button>Inside</button></dialog></>` })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([])
  })

  test("models import-resolved Radix drivers, vetoed dismissals, and controlled roots", async () => {
    const good = await verify({ "Managed.tsx": radix() })
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(1)
    const blocked = await verify({ "Blocked.tsx": radix("", "onEscapeKeyDown={(event) => event.preventDefault()}", "<button>Close</button>") })
    expect(blocked.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) })])
    const controlled = await verify({ "Controlled.tsx": radix("open={true} onOpenChange={() => {}}", "", "<D.Close>Close</D.Close>") })
    expect(controlled.findings.some((finding) => finding.meta?.focusFinding === "focus-trap" && finding.level === "model-checked")).toBe(true)
    const override = await verify({ "Override.tsx": radix("", "onCloseAutoFocus={(event) => event.preventDefault()}") })
    expect(override.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "invalid-return-target" }) })])
  })

  test("renders re-exported dialog parts through a local wrapper", async () => {
    const result = await verify({
      "primitives.ts": `export { Root as Shell, Trigger as Start, Content as Panel, Close as End } from '@radix-ui/react-dialog'`,
      "wrap.tsx": `import { Panel } from './primitives'; export const Frame = ({children}) => <Panel>{children}</Panel>`,
      "Page.tsx": `import { Shell, Start, End } from './primitives'; import { Frame as Box } from './wrap'; export const Page = () => <Shell><Start>Open</Start><Box><End>Done</End></Box></Shell>`,
    })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([expect.objectContaining({ ruleId: ID, subject: expect.stringMatching(/^wrap\.tsx:1:/), level: "model-checked" })])
  })

  test("keeps React Native dismissal distinct from browser focus and reports per platform boundary", async () => {
    const combined = await verify({ "Native.tsx": native("() => change(false)"), "Web.tsx": custom(guard) })
    expect(combined.findings).toEqual([
      expect.objectContaining({
        code: ID,
        location: expect.stringMatching(/^Native\.tsx:/),
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("native platform"),
      }),
    ])
    expect(combined.proved).toEqual([expect.objectContaining({ ruleId: ID, subject: expect.stringMatching(/^Web\.tsx:/) })])
    const blocked = await verify({ "Native.tsx": native("() => {}") })
    expect(blocked.findings).toContainEqual(expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) }))
    expect(blocked.proved).toEqual([])
  })

  test("uses real finite render alternatives for conditional disabled and hidden controls", async () => {
    const source = custom(guard)
      .replace("function Editor()", "function Editor({ hidden }: { hidden: boolean })")
      .replace("ref={tail} onClick={dismiss}", "ref={tail} disabled={hidden} onClick={dismiss}")
      .replace("if (!reverse && document.activeElement === tail.current)", "if (!reverse && (document.activeElement === tail.current || hidden))")
    const valid = await verify({ "Branch.tsx": source })
    expect(valid.findings).toEqual([])
    expect(valid.proved).toHaveLength(1)
    const disabled = await verify({ "Branch.tsx": source.replace(" || hidden", "") })
    const witness = disabled.findings.find((f) => f.meta?.focusFinding === "focus-leaves-modal")
    expect(witness).toMatchObject({ code: ID, level: "model-checked", severity: "error" })
    expect(JSON.parse(witness!.counterexample!)[0]).toMatchObject({ event: expect.stringContaining("hidden=true") })
  })

  test("reports unsupported focus effects and a state cap instead of a successful sibling clearing them", async () => {
    const opaque = custom(guard.replace("dismiss(); return", "setTimeout(dismiss, 1); return"))
    const result = await verify({ "Unknown.tsx": opaque, "Safe.tsx": custom(guard) })
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        code: ID,
        location: expect.stringMatching(/^Unknown\.tsx:/),
        severity: "inconclusive",
        level: "unverified",
        message: expect.stringContaining("setTimeout"),
      })
    )
    expect(result.proved).toEqual([expect.objectContaining({ ruleId: ID, subject: expect.stringMatching(/^Safe\.tsx:/) })])
    const capped = await verify({ "Safe.tsx": custom(guard) }, 1)
    expect(capped.proved).toEqual([])
    expect(capped.findings).toContainEqual(expect.objectContaining({ code: ID, severity: "inconclusive", level: "unverified", message: expect.stringContaining("1-state bound") }))
    const [cancelled] = await extractFocusGraphs({ filePath: "Safe.tsx", source: custom(guard), signal: AbortSignal.abort() })
    expect(verifyFocusGraph(cancelled!.graph).findings).toContainEqual(
      expect.objectContaining({ code: "unsupported-focus-flow", severity: "inconclusive", message: expect.stringContaining("cancelled") })
    )
  })
})

describe("serialized focus proof", () => {
  test("counts checked lifecycle obligations for model receipts and leaves closed dialogs unproved", async () => {
    const [closed] = await extractFocusGraphs({ filePath: "Closed.tsx", source: `export const Closed = () => <dialog><button>Close</button></dialog>` })
    expect(closed?.graph.nodes.length).toBeGreaterThan(0)
    expect(verifyFocusGraph(closed!.graph).evidence?.checked).toBe(0)
    const observed = await verify({ "closed.focus.json": JSON.stringify(closed?.graph) })
    expect(observed.proved).toEqual([])
    expect(observed.inconclusive).toBe(true)

    const [open] = await extractFocusGraphs({ filePath: "Open.tsx", source: radix() })
    const proven = await verify({ "open.focus.json": JSON.stringify(open?.graph) })
    expect(proven.findings).toEqual([])
    expect(proven.proved).toEqual([expect.objectContaining({ ruleId: ID, subject: ID, level: "model-checked" })])

    const invalid = { ...open?.graph, lifecycle: { ...open?.graph.lifecycle, steps: [{ from: 0, action: "tab", event: "Tab", to: 10000 }] } }
    const malformed = await verify({ "bad.focus.json": JSON.stringify(invalid) })
    expect(malformed.findings).toEqual([expect.objectContaining({ code: ID, severity: "inconclusive", level: "unverified", message: expect.stringContaining("malformed") })])
    expect(malformed.proved).toEqual([])
  })
})

test("orders a focus microtask around the commit that removes inert from the opener", async () => {
  const template = custom(guard).replace('id="open" ref={start}', 'id="open" ref={start} inert={visible}')
  const good = await verify({ "Microtask.tsx": template.replace("change(false); start.current?.focus()", "change(false); queueMicrotask(() => start.current?.focus())") })
  expect(good.findings).toEqual([])
  expect(good.proved).toHaveLength(1)
  const bad = await verify({ "Microtask.tsx": template.replace("change(false); start.current?.focus()", "queueMicrotask(() => start.current?.focus()); change(false)") })
  const issue = bad.findings.find((finding) => finding.meta?.focusFinding === "invalid-return-target")
  expect(issue).toMatchObject({ code: ID, level: "model-checked" })
  expect(JSON.parse(issue!.counterexample!).at(-1)).toMatchObject({ event: "Escape", focus: "document" })
})
