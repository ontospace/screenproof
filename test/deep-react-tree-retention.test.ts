import { expect, test } from "bun:test"
import { verifyIdentityLeak, verifyPingPong, verifyReconcileHydration } from "../src/verify/deep/react-tree"
import { sharedSourceTree } from "../src/verify/deep/react-tree/runtime"
import { visitUpdates } from "../src/verify/deep/react-tree/event-graph"
import { concrete } from "../src/verify/react/values"

const index = "react-index-key-stateful-list",
  control = "controlled-uncontrolled-transition"
const feedback = "react-tree-ping-pong-divergence"
const source = (body: string) => [
  {
    path: "Rows.tsx",
    code: `import {Fragment,createContext,memo,useContext,useEffect,useState,useRef} from "react"
${body}`,
  },
]
type Mode = "stable" | "implicit" | "index" | "replace" | "wrapper" | "owner" | "group" | "fragment" | "string"
const reorder = (mode: Mode) => {
  const key = mode === "implicit" ? "" : `key={${mode === "index" ? "position" : mode === "string" ? "swap?String(id):id" : "id"}}`
  const item = mode === "fragment" ? `<Fragment ${key}><Cell id={id} swap={swap}/></Fragment>` : `<Cell ${key} id={id} swap={swap}/>`
  return source(`function Field({id,swap}) {
    const [initial]=useState(id)
    return <input data-initial={initial} data-id={id} value={initial===id&&swap?"next":undefined}/>
  }
  function Other({id,swap}) {
    const [initial]=useState(id)
    return <input data-initial={initial} data-id={id} value={initial===id&&swap?"next":undefined}/>
  }
  const Left=memo(Field), Right=memo(Field)
  export function List() {
    const [swap,set]=useState(false)
    const Cell=${mode === "replace" ? "swap?Other:Field" : mode === "wrapper" ? "swap?Right:Left" : "Field"}
    const Group=${mode === "group" ? "swap?'main':'aside'" : "'main'"}
    return <section>
      <button onClick={()=>set(true)}/>
      <Group ${mode === "owner" ? 'key={swap?"second":"first"}' : ""}>
        {(swap?[2,1]:[1,2]).map((id,position)=>${item})}
      </Group>
      <aside><Field key={1} id={9} swap={false}/></aside>
    </section>
  }`)
}

test("keyed state, unkeyed positions and type/parent changes select the corresponding committed rows", async () => {
  for (const mode of ["stable", "implicit", "index", "replace", "wrapper", "owner", "group", "fragment", "string"] as const) {
    const files = reorder(mode),
      opts = {}
    const tree = await sharedSourceTree(files, opts)
    expect(tree?.incomplete, mode).toEqual([])
    const paths: unknown[] = []
    await visitUpdates(tree!.roots[0]!, tree!.paths[0]!, opts, {
      code: control,
      onCommit: async ({ next, action }) => {
        if (action !== "onClick") return
        paths.push(
          next.hosts
            .filter((host) => host.node.tag === "input")
            .map((host) => {
              const scalar = (name: string) => {
                const value = concrete(host.node.props.get(name)!)
                return value.kind === "literal" ? value.value : undefined
              }
              return [host.fiber.reused, scalar("data-initial"), scalar("data-id")]
            })
        )
      },
      incomplete: (reason) => {
        throw Error(reason)
      },
    })
    const remount = mode === "owner" || mode === "group" || mode === "replace" || mode === "wrapper"
    const positional = mode === "implicit" || mode === "index"
    expect(paths, mode).toEqual([
      [
        [!remount, positional ? 1 : 2, 2],
        [!remount, positional ? 2 : 1, 1],
        [true, 9, 9],
      ],
    ])
    const moved = await verifyReconcileHydration(files, opts)
    if (positional) {
      expect(moved.findings, mode).toContainEqual(
        expect.objectContaining({
          code: index,
          severity: "error",
          level: "smt-proved",
          component: "List",
          counterexample: expect.stringMatching(/Same item at position 0 .*onClick.*position 1/),
        })
      )
      expect(moved.proved.some((p) => p.ruleId === "deep/react/" + index)).toBe(false)
    } else {
      expect(moved.findings, mode).toEqual([])
      expect(moved.proved, mode).toContainEqual(
        expect.objectContaining({
          ruleId: "deep/react/" + index,
          level: "smt-proved",
          subject: expect.stringContaining("List (Rows.tsx:"),
          detail: expect.stringContaining(remount ? "changed parent or element type" : "keeps its identity moving from position"),
        })
      )
    }
    const rendered = await verifyIdentityLeak(files, opts)
    if (!remount && !positional) {
      expect(rendered.findings, mode).toContainEqual(
        expect.objectContaining({
          code: control,
          severity: "error",
          component: "Cell",
          level: "smt-proved",
          counterexample: expect.stringMatching(/onClick.*controlled.*Retained key "1" moved from position 0 to 1/),
        })
      )
    } else {
      expect(rendered.findings, mode).toEqual([])
      expect(rendered.proved.some((p) => p.ruleId === "deep/react/" + control && p.level === "smt-proved")).toBe(true)
    }
  }
}, 30000)

test("a memo bailout keeps the previous render but a local update, provider or ref change forces a render", async () => {
  for (const mode of ["compare", "local", "context", "ref"]) {
    for (const change of [true, false]) {
      const report = await verifyIdentityLeak(
        source(`
        const Theme=createContext(false)
        const Field=memo(function Field({ready,ref}){
          const [local,write]=useState(false)
          const value=useContext(Theme)
          return <input onClick={()=>write(${mode === "local" && change})}
            value={${mode === "context" ? "value" : mode === "local" ? "local" : "ready"}?"ready":undefined}/>
        }, (old,next)=>${mode === "compare" && change ? "old.ready===next.ready" : "true"})
        export function Panel(){
          const [on,set]=useState(false)
          const a=useRef(null),b=useRef(null)
          return <section><button onClick={()=>set(true)}/>
            <Theme.Provider value={${mode === "context" && change ? "on" : "false"}}>
              <Field ready={on} ref={on?${mode === "ref" && change ? "b" : "a"}:a}/>
            </Theme.Provider></section>
        }`)
      )
      if (change)
        expect(report.findings, mode).toContainEqual(
          expect.objectContaining({
            code: control,
            severity: "error",
            level: "smt-proved",
            component: "Field",
            counterexample: expect.stringContaining("onClick"),
          })
        )
      else {
        expect(report.findings, mode).toEqual([])
        expect(report.proved, mode).toContainEqual(
          expect.objectContaining({ ruleId: "deep/react/" + control, level: "smt-proved", subject: expect.stringContaining("Field (Rows.tsx:") })
        )
      }
    }
  }
}, 30000)

test("default shallow memo equality can skip a no-deps effect when its parent rerenders", async () => {
  const run = async (token: string) =>
    verifyPingPong(
      source(`
    const Item=memo(function Item({token,flip}){
      useEffect(()=>{flip(x=>!x)})
      return <h1>{token.label}</h1>
    })
    const stable={label:"A"}
    export function App(){
      const [on,set]=useState(false)
      return <Item token={${token}} flip={set}/>
    }`)
    )
  const bad = await run("{...stable}")
  expect(bad.findings).toContainEqual(
    expect.objectContaining({ code: feedback, severity: "error", level: "bounded-model-checked", counterexample: expect.stringMatching(/false -> true.*true -> false/) })
  )
  const good = await run("stable")
  expect(good.findings).toEqual([])
  expect(good.proved).toContainEqual(
    expect.objectContaining({ ruleId: "deep/react/" + feedback, level: "bounded-model-checked", subject: expect.stringContaining("App (Rows.tsx:") })
  )
}, 30000)

test("an unresolved memo comparator cannot certify a prop-driven control transition", async () => {
  const result = await verifyIdentityLeak(
    source(`
    declare const compare: (previous:any,next:any)=>boolean
    const Field=memo(({value})=><input value={value}/>,compare)
    export function Panel(){
      const [text,set]=useState(undefined)
      return <section><button onClick={()=>set("A")}/><Field value={text}/></section>
    }`)
  )
  expect(result.findings).toContainEqual(
    expect.objectContaining({ code: control, severity: "inconclusive", level: "unverified", message: expect.stringContaining("memo comparator") })
  )
  expect(result.proved.some((p) => p.ruleId === "deep/react/" + control)).toBe(false)
})

test("a custom comparator can keep old props while local state and consumed context force the inner render", async () => {
  for (const mode of ["local", "context", "both"]) {
    const check = async (accept: boolean) =>
      verifyIdentityLeak(
        source(`
      const Theme=createContext(false)
      const Text=memo(function Text({advance,label}){
        const [local,set]=useState(false)
        const context=useContext(Theme)
        const changed=${mode === "both" ? "local&&context" : mode}
        return <input value={changed&&!label?"stale":undefined}
          onClick={()=>{advance(true);${mode === "context" ? "" : "set(true)"}}}/>
      },(a,b)=>${accept ? "true" : "a.label===b.label"})
      export function App(){
        const [on,set]=useState(false)
        return <Theme.Provider value={${mode === "local" ? "false" : "on"}}>
          <Text advance={set} label={on}/>
        </Theme.Provider>
      }`)
      )
    const stale = await check(true)
    expect(stale.findings, mode).toContainEqual(
      expect.objectContaining({ code: control, severity: "error", component: "Text", level: "smt-proved", counterexample: expect.stringContaining("onClick") })
    )
    const refreshed = await check(false)
    expect(refreshed.findings, mode).toEqual([])
    expect(refreshed.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + control, subject: expect.stringContaining("Text (Rows.tsx:"), level: "smt-proved" }))
  }
}, 30000)

test("a second event uses the memoized handler that actually survived the first commit", async () => {
  for (const mode of ["wrapper", "callback", "compiler"]) {
    const check = async (preserve: boolean) => {
      const callback =
        mode === "wrapper"
          ? "const fn=live"
          : mode === "callback"
            ? `const fn=useCallback(live,[${preserve ? "" : "version"}])`
            : `const $=allocate(2)
            if(${preserve ? '$[0]===Symbol.for("react.memo_cache_sentinel")' : "$[0]!==version"}){
              $[0]=version
              $[1]=live
            }
            const fn=$[1]`
      return verifyIdentityLeak(
        source(`
        import {useCallback} from "react"
        import {c as allocate} from "react/compiler-runtime"
        const Save=memo(function Save({submit}){return <button id="submit" onClick={submit}/>},
          (a,b)=>${mode === "wrapper" && preserve ? "true" : "a.submit===b.submit"})
        export function App(){
          const [version,advance]=useState(0)
          const [saved,save]=useState(-1)
          const live=()=>save(version)
          ${callback}
          return <section>
            <button id="advance" onClick={()=>{advance(1);save(-1)}}/>
            <Save submit={fn}/>
            <input value={version===1&&saved===0?"stale":undefined}/>
          </section>
        }`)
      )
    }
    const stale = await check(true)
    expect(stale.findings, mode).toContainEqual(
      expect.objectContaining({
        code: control,
        severity: "error",
        component: "App",
        level: "smt-proved",
        counterexample: "Mount uncontrolled -> onClick (#advance) -> commit -> onClick (#submit) -> render controlled.",
      })
    )
    const fresh = await check(false)
    expect(fresh.findings, mode).toEqual([])
    expect(fresh.proved).toContainEqual(
      expect.objectContaining({
        ruleId: "deep/react/" + control,
        level: "smt-proved",
        subject: expect.stringContaining("App (Rows.tsx:"),
        detail: expect.stringContaining("All finite sequences of settled host events"),
      })
    )
  }
}, 30000)
