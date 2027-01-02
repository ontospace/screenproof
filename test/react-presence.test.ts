import { expect, test } from "bun:test"
import { verifyCommitOrder } from "../src/verify/deep/react-tree/commit-order"

const read = async (body: string) => {
  const code = `export function Indicator({value}:{value:number}){
    const previous=useRef<number|null>(null)
    useEffect(()=>{previous.current=value},[value])
    ${body}
  }`
  return verifyCommitOrder([{ path: "Indicator.tsx", code }])
}
const rule = "commit-order-render-reads-uncommitted-ref"

test("an empty ref can answer a presence test before it has a payload", async () => {
  for (const body of [
    "return <p>{previous.current !== null && value>previous.current}</p>",
    "const old=previous.current;return <p>{null === old ? false : value > old}</p>",
    "return <p>{previous.current ?? 0}</p>",
    'const key="current";return <p>{previous[key] != null}</p>',
  ]) {
    const report = await read(body)
    expect(report.findings).toEqual([])
    expect(report.proved).toContainEqual(expect.objectContaining({ level: "smt-proved", detail: expect.stringContaining("empty ref") }))
    expect(report.receipts).toContainEqual(expect.objectContaining({ engine: "bayleaf", status: "verified", projection: "holds" }))
  }
}, 30000)

test("a presence test cannot cover a second load or another use of the same value", async () => {
  for (const body of [
    "return <p>{previous.current}</p>",
    "const old=previous.current; return <p>{old !== null}{old}</p>",
    "return <p>{previous.current!==null || previous.current}</p>",
    "return <p>{previous.current!==undefined && previous.current}</p>",
    "const alias=previous;return <p>{alias.current !== null}{previous.current}</p>",
  ]) {
    const report = await read(body)
    expect(report.receipts).toContainEqual(expect.objectContaining({ engine: "bayleaf", status: "verified", projection: "violated" }))
    expect(report.findings).toContainEqual(expect.objectContaining({ level: "smt-proved", component: "Indicator", file: "Indicator.tsx", line: 4, code: rule }))
  }
}, 45000)
