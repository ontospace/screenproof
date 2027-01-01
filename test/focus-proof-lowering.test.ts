import { describe, expect, test } from "bun:test"
import { runRules } from "../src/index"
import { corePlugin } from "../src/plugins"

const ID = "core/focus-trap"
const verify = async (code: string) =>
  runRules({
    target: "focus integration",
    project: { rootDir: ".", files: ["Dialog.tsx"], readFile: () => code },
    config: { rules: { [ID]: "error" }, engines: { maxStates: 200 } },
    builtInPlugins: [corePlugin],
  })

const wrappedRadix = (forward = true, prevent = false) => `
  import { Dialog as Primitive } from 'radix-ui'
  import { forwardRef } from 'react'
  const Button = forwardRef(({label, ...attrs}, ref) => <button {...attrs} ${forward ? "ref={ref}" : ""}>{label}</button>)
  const Surface = forwardRef(({children, ...attrs}, ref) => <section {...attrs} ref={ref}>{children}</section>)
  export function Editor() {
    return <Primitive.Root>
      <Primitive.Trigger asChild><Button id="trigger" label="Go" /></Primitive.Trigger>
      <Primitive.Portal>
        <Primitive.Content asChild><Surface>
          <Primitive.Close asChild><Button id="dismiss" label="Close" ${prevent ? "onClick={e => e.preventDefault()}" : ""} /></Primitive.Close>
        </Surface></Primitive.Content>
      </Primitive.Portal>
    </Primitive.Root>
  }
`

const listener = (trap: string, close: string, mark = "") => `
  import { useEffect, useLayoutEffect, useRef, useState } from 'react'
  export const Demo = () => {
    const [open, setOpen] = useState(false)
    const opener = useRef(null)
    const root = useRef(null)
    const last = useRef(null)
    const didOpen = useRef(false)
    useLayoutEffect(() => {
      if (!open && didOpen.current) opener.current?.focus()
      didOpen.current = open
    }, [open])
    useEffect(() => {
      if (!open) return
      const handler = (ev) => {
        if (ev.key === 'Escape') { ${close}; return }
        if (ev.key !== 'Tab') return
        const candidate = root.current?.querySelectorAll('button:not([disabled]), input:not([disabled]), [href]')
        if (!candidate?.length) return
        const first = candidate[0]
        const end = candidate.at(-1)
        ${trap}
      }
      document.addEventListener('keydown', handler, true)
      return () => document.removeEventListener('keydown', handler, true)
    }, [open])
    return <>
      <button ref={opener} id="opener" onClick={() => setOpen(true)} ${mark}>Launch</button>
      {open && <div ref={root} role="dialog" aria-modal="true">
        <input id="first" autoFocus />
        <button id="excluded" disabled>Hidden in order</button>
        <button ref={last} id="end" onClick={() => setOpen(false)}>Done</button>
      </div>}
      <button id="outside">Outside</button>
    </>
  }
`
const WRAP = `
  const edge = ev.shiftKey ? first : end
  if (document.activeElement === edge) {
    ev.preventDefault()
    const destination = ev.shiftKey ? end : first
    destination.focus()
  }
`

describe("focus lowering integration", () => {
  test("uses the host supplied by Radix slots and checks whether its wrapper forwards the ref", async () => {
    const good = await verify(wrappedRadix())
    expect(good.findings).toEqual([])
    expect(good.proved).toEqual([expect.objectContaining({ ruleId: ID, level: "model-checked" })])
    const droppedRef = await verify(wrappedRadix(false))
    expect(droppedRef.findings).toContainEqual(
      expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "invalid-return-target" }) })
    )
    const prevented = await verify(wrappedRadix(true, true))
    expect(prevented.findings).toEqual([])
    expect(prevented.proved).toHaveLength(1) // Escape remains available.
  })

  test("models document listeners, actual query results and restoration after the close commit", async () => {
    const good = await verify(listener(WRAP, "setOpen(false)", "inert={open}"))
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(1)
    const disabled = await verify(listener(WRAP, "setOpen(false)", "disabled={didOpen.current}"))
    expect(disabled.findings).toContainEqual(
      expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "invalid-return-target" }) })
    )
    expect(disabled.proved).toEqual([])
  })

  test("preserves an outside focus move even when the handler moves back before returning", async () => {
    const code = listener(WRAP.replace("destination.focus()", `document.getElementById('outside')?.focus(); destination.focus()`), "setOpen(false)")
    const broken = await verify(code)
    const leak = broken.findings.find((finding) => finding.meta?.focusFinding === "focus-leaves-modal")
    expect(leak).toMatchObject({ code: ID, severity: "error", level: "model-checked" })
    expect(JSON.parse(leak!.counterexample!).at(-1)).toMatchObject({ event: expect.stringContaining("Tab"), focus: "outside" })
  })

  test("pairs Headless UI controlled callbacks with the actual open and closed render states", async () => {
    const source = `
      import { Dialog as Box, DialogPanel as Panel } from '@headlessui/react'
      import { useState } from 'react'
      export function Account() {
        const [visible, update] = useState(false)
        return <><button id="opener" onClick={() => update(true)}>Account</button>
          <Box open={visible} onClose={() => update(false)}><Panel><input id="name" /></Panel></Box>
        </>
      }
    `
    const good = await verify(source)
    expect(good.findings).toEqual([])
    expect(good.proved).toHaveLength(1)
    const broken = await verify(source.replace("update(false)", "update(true)"))
    expect(broken.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) })])
  })

  test("keeps the browser chrome transition separate while a native HTML dialog blocks the underlying document", async () => {
    const source = `
      import { useRef } from 'react'
      export const Pager = () => {
        const panel = useRef(null)
        return <><button onClick={() => panel.current.showModal()} id="launch">Open</button>
          <dialog ref={panel}><button id="only" onClick={() => panel.current.close()}>Close</button></dialog><button id="outside">Background</button></>
      }
    `
    const result = await verify(source)
    expect(result.findings).toEqual([])
    expect(result.proved).toHaveLength(1)
  })
})

test("checks the surviving opener when a nested dialog closes with its parent", async () => {
  const source = `
    import { Root, Content, Trigger, Close } from '@radix-ui/react-dialog'
    import { useState } from 'react'
    export const Nested = () => {
      const [outerOpen, setOuter] = useState(false)
      return <Root open={outerOpen} onOpenChange={setOuter}>
        <Trigger id="opener">Open</Trigger>
        <Content>
          <Close>Close Outer</Close>
          <Root><Trigger id="inner-opener">Open Inner</Trigger><Content>
            <Close>Close Inner</Close>
            <button onClick={() => setOuter(false)}>Close Both</button>
          </Content></Root>
        </Content>
      </Root>
    }
  `
  const result = await verify(source)
  expect(result.findings).toEqual([])
  expect(result.proved).toHaveLength(2)
})

test("evaluates a module initializer write through an alias before lowering Escape", async () => {
  const source = `
    import { Root, Content, Trigger } from '@radix-ui/react-dialog'
    const policy = { veto: true }
    const alias = policy
    function configure(options) {
      if (options === alias) options.veto = false
    }
    configure(policy)
    export const Panel = () => <Root><Trigger>Open</Trigger><Content onEscapeKeyDown={e => { if (policy.veto) e.preventDefault() }}><input /></Content></Root>
  `
  const good = await verify(source)
  expect(good.findings).toEqual([])
  expect(good.proved).toHaveLength(1)
  const blocked = await verify(source.replace("options === alias", "options !== alias"))
  expect(blocked.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) })])
})

test("dispatches HTML dialog cancel through its React ancestors before taking the cancel default", async () => {
  const source = `
    import {useRef} from 'react'
    export function Overlay() {
      const panel = useRef(null)
      return <div onCancel={event => event.preventDefault()}>
        <button onClick={() => panel.current.showModal()}>Open</button>
        <dialog ref={panel}><input autoFocus /></dialog>
      </div>
    }
  `
  const blocked = await verify(source)
  expect(blocked.findings).toEqual([expect.objectContaining({ code: ID, level: "model-checked", meta: expect.objectContaining({ focusFinding: "focus-trap" }) })])
  const allowed = await verify(source.replace("event.preventDefault()", "event.stopPropagation()"))
  expect(allowed.findings).toEqual([])
  expect(allowed.proved).toHaveLength(1)
})

test("reaches an HTML dialog through a host alias and observes a programmatic blur during Tab", async () => {
  const source = `
    import {useRef} from 'react'
    const Popup = 'dialog' as const
    export function App() {
      const panel = useRef(null)
      return <><button onClick={() => panel.current.showModal()}>Open</button>
        <Popup ref={panel} onKeyDown={e => { if (e.key === 'Tab') { e.preventDefault(); e.target.blur() } }}>
          <button id="inside" onClick={() => panel.current.close()}>Done</button>
        </Popup></>
    }
  `
  const broken = await verify(source)
  const finding = broken.findings.find((item) => item.meta?.focusFinding === "focus-leaves-modal")
  expect(finding).toMatchObject({ code: ID, level: "model-checked", severity: "error" })
  expect(JSON.parse(finding!.counterexample!).at(-1)).toMatchObject({ event: "Tab", focus: "document" })
  const valid = await verify(source.replace("e.target.blur()", "e.target.focus()"))
  expect(valid.findings).toEqual([])
  expect(valid.proved).toHaveLength(1)
})
