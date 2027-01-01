import { expect, test } from "bun:test"
import { verifyConcurrent, verifyReconcileHydration } from "../src/verify/deep/react-tree"

const keyRule = "react-unstable-or-duplicate-key"
const suspense = "concurrent-use-promise-livelock"
const hydration = "react-hydration-nondeterministic-render"

test("the automatic JSX runtimes keep config children and the distinct positional key", async () => {
  for (const dev of [true, false]) {
    const run = async (property: string) => {
      const call = dev ? "jsxDEV" : "jsx"
      const args = dev ? ',false,{fileName:"view.tsx"},this' : ""
      const make = (tag: string, config: string, key: string) => `ui.${call}("${tag}",${config},${key}${args})`
      return verifyReconcileHydration([
        {
          path: "Tile.js",
          code: `import * as ui from "react/${dev ? "jsx-dev-runtime" : "jsx-runtime"}";
export function Tile(){return ui.${dev ? "jsxDEV" : "jsxs"}(ui.Fragment,{children:[${make("b", '{children:"alpha"}', "1")},${make("i", '{children:"beta",key:' + property + "}", "2")}]},undefined${args})}`,
        },
      ])
    }
    const duplicate = await run('"1"')
    expect(duplicate.findings).toContainEqual(
      expect.objectContaining({
        code: keyRule,
        file: "Tile.js",
        component: "Tile",
        line: 2,
        level: "smt-proved",
        severity: "error",
        counterexample: '<b> key "1" and <i> key "1" collide.',
      })
    )
    expect(duplicate.proved).toEqual([])
    const safe = await run("undefined")
    expect(safe.findings).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + keyRule, subject: "Tile (Tile.js:2)", level: "smt-proved" }))
  }
})

test("compiler output can use aliased automatic JSX imports across project path mappings", async () => {
  const run = async (request: string) => {
    const card = {
      path: "src/view/Card.js",
      code: `import {jsx as element} from "react/jsx-runtime"
 import {c as cache} from "react/compiler-runtime"
 import {use} from "react"
 const shared=Promise.resolve(7)
 export function Card(){
   const slots=cache(1)
   if(slots[0]===Symbol.for("react.memo_cache_sentinel")) slots[0]=${request}
   const value=use(slots[0])
   return element("p",{children:value})
 }`,
    }
    const app = {
      path: "src/App.js",
      imports: new Map([["@view/Card", "src/view/Card.js"]]),
      code: `
 import {jsx as render} from "react/jsx-runtime"
 import {Suspense as Boundary} from "react"
 import {Card as Panel} from "@view/Card"
 import {createRoot} from "react-dom/client"
 export function App(){ return render(Boundary,{fallback:"pending",children:render(Panel,{})}) }
 createRoot(mount).render(render(App,{}))`,
    }
    return verifyConcurrent([card, app])
  }
  const unstable = await run("Promise.resolve(7)")
  expect(unstable.findings).toContainEqual(
    expect.objectContaining({
      code: suspense,
      severity: "error",
      file: "src/view/Card.js",
      line: 8,
      level: "smt-proved",
      counterexample: expect.stringContaining("restart before commit"),
    })
  )
  expect(unstable.proved.filter((item) => item.ruleId === "deep/react/" + suspense)).toEqual([])
  const stable = await run("shared")
  expect(stable.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + suspense, level: "smt-proved", subject: expect.stringContaining("(src/view/Card.js:8)") }))
  expect(stable.findings).toEqual([])
  expect(stable.proved).toContainEqual(
    expect.objectContaining({ ruleId: "deep/react/concurrent-use-missing-suspense", subject: "Panel (src/view/Card.js:8)", level: "smt-proved" })
  )
}, 30000)

test("jsxDEV source metadata and positional keys cannot replace the children of a hydration entry", async () => {
  const check = async (label: string) =>
    verifyReconcileHydration([
      {
        path: "Badge.js",
        code: 'import {jsxDEV as j} from "react/jsx-dev-runtime";export function Badge({children}){return j("b",{children},"inner",false,{fileName:"Badge.tsx"},this)}',
      },
      {
        path: "server.js",
        code: 'import {jsx} from "react/jsx-runtime";import {Badge} from "./Badge";import {renderToString} from "react-dom/server";export const html=renderToString(jsx(Badge,{children:"server"},"key"))',
      },
      {
        path: "client.js",
        code: `import {jsx as h} from "react/jsx-runtime";import {Badge} from "./Badge";import {hydrateRoot} from "react-dom/client";hydrateRoot(root,h(Badge,{children:"${label}"},"key"))`,
      },
    ])
  const changed = await check("client")
  expect(changed.findings).toContainEqual(
    expect.objectContaining({
      code: hydration,
      severity: "error",
      level: "static-ir-proved",
      component: "Badge",
      counterexample: expect.stringContaining('SSR "server", CSR "client"'),
    })
  )
  const safe = await check("server")
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + hydration, subject: "Badge (Badge.js:1)", level: "static-ir-proved" }))
})
