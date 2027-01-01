import { invalid, unknown, valueOf, type Reading } from "../../../extract/css/cascade"
import { singleColor } from "../../../extract/css/color"
import { cssWords, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "../../../extract/css/syntax"

export const transformProperties = ["transform", "translate", "rotate", "scale", "perspective"] as const
export const filterProperties = ["filter", "backdrop-filter"] as const

type Dimension = "number" | "zero" | "percent" | "length" | "angle" | "unsupported" | "invalid"
const lengths = new Set(
  "px cm mm q in pc pt em rem ex rex cap rcap ch rch ic ric lh rlh vw vh vi vb vmin vmax svw svh svi svb svmin svmax lvw lvh lvi lvb lvmin lvmax dvw dvh dvi dvb dvmin dvmax cqw cqh cqi cqb cqmin cqmax".split(
    " "
  )
)
const angles = new Set(["deg", "rad", "grad", "turn"])
const filterNumbers = new Set(["brightness", "contrast", "grayscale", "invert", "opacity", "saturate", "sepia"])
const dimension = (tokens: readonly CssToken[]): Dimension => {
  const [first, unit] = tokens
  if (first?.kind === "ident" && isSymbol(unit, "(")) return "unsupported"
  if (first?.kind !== "number" || !Number.isFinite(Number(first.value))) return "invalid"
  if (tokens.length === 1) return Number(first.value) === 0 ? "zero" : "number"
  if (tokens.length !== 2 || unit?.gap === true) return "invalid"
  if (isSymbol(unit, "%")) return "percent"
  if (unit?.kind !== "ident") return "invalid"
  const name = unit.value.toLowerCase()
  return lengths.has(name) ? "length" : angles.has(name) ? "angle" : "invalid"
}

const valid = (term: Dimension, kind: "number" | "ratio" | "length" | "relative" | "angle"): boolean =>
  term === "zero" || (kind === "ratio" && (term === "number" || term === "percent")) || (kind === "relative" && (term === "length" || term === "percent")) || term === kind

interface FunctionValue {
  readonly name: string
  readonly body: readonly CssToken[]
}

const parseFunctions = (tokens: readonly CssToken[]): readonly FunctionValue[] | undefined => {
  const output: FunctionValue[] = []
  for (let at = 0; at < tokens.length; at += 1) {
    const token = tokens[at]!
    if (token.kind === "space") continue
    if (token.kind !== "ident" || tokens[at + 1]?.gap === true || !isSymbol(tokens[at + 1], "(")) return undefined
    const end = matchingEnd(tokens, at + 1)
    if (end < 0) return undefined
    output.push({ name: token.value.toLowerCase(), body: trimCss(tokens.slice(at + 2, end)) })
    at = end
  }
  return output
}

type Argument = "number" | "ratio" | "length" | "relative" | "angle"
const transformSignature: Readonly<Record<string, readonly [number, readonly Argument[]]>> = {
  matrix: [6, ["number", "number", "number", "number", "number", "number"]],
  matrix3d: [16, Array<Argument>(16).fill("number")],
  translate: [1, ["relative", "relative"]],
  translatex: [1, ["relative"]],
  translatey: [1, ["relative"]],
  translatez: [1, ["length"]],
  translate3d: [3, ["relative", "relative", "length"]],
  rotate: [1, ["angle"]],
  rotatex: [1, ["angle"]],
  rotatey: [1, ["angle"]],
  rotatez: [1, ["angle"]],
  rotate3d: [4, ["number", "number", "number", "angle"]],
  scale: [1, ["ratio", "ratio"]],
  scalex: [1, ["ratio"]],
  scaley: [1, ["ratio"]],
  scalez: [1, ["ratio"]],
  scale3d: [3, ["ratio", "ratio", "ratio"]],
  skew: [1, ["angle", "angle"]],
  skewx: [1, ["angle"]],
  skewy: [1, ["angle"]],
  perspective: [1, ["length"]],
}

const transforms = (name: string, body: readonly CssToken[]): Reading<boolean> => {
  if (name === "perspective" && body.length === 1 && isIdent(body[0], "none")) return valueOf(true)
  const signature = transformSignature[name]
  if (signature === undefined) return invalid
  const arguments_ = splitCss(body, (token) => isSymbol(token, ","))
  if (arguments_.length < signature[0] || arguments_.length > signature[1].length) return invalid
  return checkDimensions(arguments_, signature[1], name === "perspective")
}

const checkDimensions = (args: readonly (readonly CssToken[])[], signature: readonly Argument[], nonnegative = false): Reading<boolean> => {
  const actual = args.map(dimension)
  if (actual.includes("unsupported")) return unknown("CSS function arguments need computed math or value substitution.")
  if (!actual.every((term, index) => valid(term, signature[index]!))) return invalid
  if (nonnegative && args.some((item) => Number(item[0]?.value) < 0)) return invalid
  return valueOf(true)
}

const filters = (name: string, body: readonly CssToken[]): Reading<boolean> => {
  if (name === "url") {
    if (body.length === 1 && body[0]?.kind === "string" && body[0].value !== "") return valueOf(true)
    if (body.length === 2 && isSymbol(body[0], "#") && body[1]?.kind === "ident") return valueOf(true)
    return unknown("This filter URL needs complete CSS URL tokenization.")
  }
  if (name === "drop-shadow") {
    const all = cssWords(body)
    const nonLength = all.filter((item) => !valid(dimension(item), "length"))
    if (nonLength.some((item) => dimension(item) === "unsupported" && isIdent(item[0], "calc"))) return unknown("Drop shadow length uses CSS math.")
    const lengths = all.filter((item) => valid(dimension(item), "length"))
    if (lengths.length < 2 || lengths.length > 3 || nonLength.length > 1 || (lengths.length === 3 && Number(lengths[2]![0]?.value) < 0)) return invalid
    if (nonLength.length === 0) return valueOf(true)
    const color = singleColor(nonLength[0]!)
    return color.kind === "value" ? valueOf(true) : color
  }
  const type = name === "blur" ? "length" : name === "hue-rotate" ? "angle" : filterNumbers.has(name) ? "ratio" : undefined
  if (type === undefined) return invalid
  return body.length === 0 ? valueOf(true) : checkDimensions([body], [type], name !== "hue-rotate")
}

const individual = (property: string, tokens: readonly CssToken[]): Reading<boolean> => {
  if (property === "perspective") return checkDimensions([tokens], ["length"], true)
  const args = cssWords(tokens)
  if (property === "translate" || property === "scale") {
    if (args.length < 1 || args.length > 3) return invalid
    return checkDimensions(args, property === "scale" ? ["ratio", "ratio", "ratio"] : ["relative", "relative", "length"])
  }
  if (args.length === 1) return checkDimensions(args, ["angle"])
  if (args.length === 2 && args.some((part) => part.length === 1 && ["x", "y", "z"].some((axis) => isIdent(part[0], axis))))
    return checkDimensions(
      args.filter((part) => !["x", "y", "z"].some((axis) => isIdent(part[0], axis))),
      ["angle"]
    )
  if (args.length === 4) {
    const terms = args.map(dimension)
    const angleFirst = terms[0] === "angle"
    return checkDimensions(args, angleFirst ? ["angle", "number", "number", "number"] : ["number", "number", "number", "angle"])
  }
  return invalid
}

export const createsFixedBlock = (property: string, tokens: readonly CssToken[]): Reading<boolean> => {
  if (tokens.length === 1 && isIdent(tokens[0], "none")) return valueOf(false)
  if (property !== "transform" && !filterProperties.some((name) => name === property)) return individual(property, tokens)
  const functions = parseFunctions(tokens)
  if (functions === undefined || functions.length === 0) return invalid
  for (const { name, body } of functions) {
    const result = property === "transform" ? transforms(name, body) : filters(name, body)
    if (result.kind !== "value") return result
  }
  return valueOf(true)
}
