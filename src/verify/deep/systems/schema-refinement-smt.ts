// Schema parsers (Zod/TypeBox/Valibot/JSON-Schema) and Z3 QF_LIRA/QF_S formatting & model parsing helpers.
import { lineOf } from "../../ast-utils"

export { lineOf }
type TsModule = typeof import("typescript")
type TsSourceFile = import("typescript").SourceFile
type TsObj = import("typescript").ObjectLiteralExpression

export interface FieldSchema {
  readonly name: string
  readonly type: "string" | "number" | "integer" | "enum" | "boolean"
  readonly nullable: boolean
  readonly optional: boolean
  readonly min?: number
  readonly max?: number
  readonly exMin?: boolean
  readonly exMax?: boolean
  readonly minLength?: number
  readonly maxLength?: number
  readonly isEmail?: boolean
  readonly enumValues?: readonly string[]
  readonly line: number
}
export interface ClientFieldConstraints {
  readonly hasInput?: boolean
  readonly inputType?: string
  readonly min?: number
  readonly max?: number
  readonly minLength?: number
  readonly maxLength?: number
  readonly required?: boolean
  readonly pattern?: string
  readonly options?: readonly string[]
  readonly nullToEmpty?: boolean
  readonly line: number
}

export const VALID_EMAIL_PROBES = ["alice+tag@sub.co.uk", "user.name@example.org", "a@b.co"]
export const EMAIL_RE_SMT =
  '(re.++ (re.+ (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re ".") (str.to_re "_") (str.to_re "+") (str.to_re "-"))) (str.to_re "@") (re.+ (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-"))) (re.+ (re.++ (str.to_re ".") (re.+ (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-"))))))'
const numMatch = (re: RegExp, text: string): number | undefined => {
  const m = re.exec(text)
  return m ? Number(m[1]) : undefined
}
const extractLiterals = (text: string): string[] => {
  const out: string[] = []
  for (const m of text.matchAll(/(?:(?:z|Type|v)\.[Ll]iteral\(\s*)?["']([^"']+)["']/g)) {
    if (m[1] !== undefined) out.push(m[1])
  }
  return out
}
export const smtStr = (s: string): string => `"${s.replace(/\\/g, "\\\\").replace(/"/g, '""')}"`
export const fmtNum = (n: number, useReal: boolean): string => {
  if (!useReal) return n < 0 ? `(- ${Math.abs(Math.trunc(n))})` : `${Math.trunc(n)}`
  const raw = Math.abs(n).toString()
  const body = raw.includes(".") ? raw : `${raw}.0`
  return n < 0 ? `(- ${body})` : body
}

const parseUnionLiterals = (text: string, re: RegExp, litRe: RegExp): string[] | undefined => {
  const m = re.exec(text)
  if (!m) return undefined
  const body = m[1]
  if (body === undefined) return undefined
  const vals = [...body.matchAll(litRe)].flatMap((x) => (x[1] !== undefined ? [x[1]] : []))
  return vals.length > 0 ? vals : undefined
}

const makeNumField = (
  name: string,
  type: "number" | "integer",
  nullable: boolean,
  optional: boolean,
  line: number,
  min?: number,
  max?: number,
  exMin?: boolean,
  exMax?: boolean
): FieldSchema => ({
  name,
  type,
  nullable,
  optional,
  line,
  ...(min !== undefined ? { min } : {}),
  ...(max !== undefined ? { max } : {}),
  ...(exMin ? { exMin } : {}),
  ...(exMax ? { exMax } : {}),
})

const makeStrField = (name: string, nullable: boolean, optional: boolean, line: number, isEmail: boolean, minLength?: number, maxLength?: number): FieldSchema => ({
  name,
  type: "string",
  nullable,
  optional,
  line,
  isEmail,
  ...(minLength !== undefined ? { minLength } : {}),
  ...(maxLength !== undefined ? { maxLength } : {}),
})

const parseZodField = (name: string, text: string, line: number): FieldSchema | undefined => {
  if (!/\bz\./.test(text)) return undefined
  const nullable = /\.(?:nullable|nullish)\(\)/.test(text) || /\bz\.null\(\)/.test(text)
  const optional = /\.(?:optional|nullish)\(\)/.test(text)
  if (/\bz\.string\(\)/.test(text)) {
    const exact = numMatch(/\.length\(\s*(\d+)\s*\)/, text)
    return makeStrField(
      name,
      nullable,
      optional,
      line,
      /\.email\(\)/.test(text),
      exact ?? numMatch(/\.min\(\s*(\d+)\s*\)/, text) ?? (/\.nonempty\(\)/.test(text) ? 1 : undefined),
      exact ?? numMatch(/\.max\(\s*(\d+)\s*\)/, text)
    )
  }
  if (/\bz\.number\(\)/.test(text)) {
    const gt = numMatch(/\.gt\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text)
    const lt = numMatch(/\.lt\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text)
    const min = gt ?? numMatch(/\.(?:min|gte)\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text) ?? (/\.(?:positive|nonnegative)\(\)/.test(text) ? 0 : undefined)
    const max = lt ?? numMatch(/\.(?:max|lte)\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text)
    return makeNumField(
      name,
      /\.int\(\)/.test(text) ? "integer" : "number",
      nullable,
      optional,
      line,
      min,
      max,
      gt !== undefined || (/\.positive\(\)/.test(text) && min === 0),
      lt !== undefined
    )
  }
  const enumM = /z\.enum\(\s*\[([^\]]*)\]\s*\)/.exec(text)
  if (enumM) return { name, type: "enum", nullable, optional, enumValues: extractLiterals(enumM[1]!), line }
  const unionVals = parseUnionLiterals(text, /z\.union\(\s*\[([\s\S]*)\]\s*\)/, /z\.literal\(\s*["']([^"']+)["']\s*\)/g)
  if (unionVals) return { name, type: "enum", nullable, optional, enumValues: unionVals, line }
  return /\bz\.boolean\(\)/.test(text) ? { name, type: "boolean", nullable, optional, line } : undefined
}

const parseTypeBoxField = (name: string, text: string, line: number): FieldSchema | undefined => {
  if (!/\bType\./.test(text)) return undefined
  const optional = /\bType\.Optional\(/.test(text)
  const nullable = /\bType\.Null\(/.test(text)
  if (/\bType\.String\(/.test(text))
    return makeStrField(name, nullable, optional, line, /format\s*:\s*["']email["']/.test(text), numMatch(/minLength\s*:\s*(\d+)/, text), numMatch(/maxLength\s*:\s*(\d+)/, text))
  if (/\bType\.(?:Number|Integer)\(/.test(text)) {
    const exMinVal = numMatch(/exclusiveMinimum\s*:\s*(-?\d+(?:\.\d+)?)/, text)
    const exMaxVal = numMatch(/exclusiveMaximum\s*:\s*(-?\d+(?:\.\d+)?)/, text)
    return makeNumField(
      name,
      /\bType\.Integer\(/.test(text) ? "integer" : "number",
      nullable,
      optional,
      line,
      exMinVal ?? numMatch(/\bminimum\s*:\s*(-?\d+(?:\.\d+)?)/, text),
      exMaxVal ?? numMatch(/\bmaximum\s*:\s*(-?\d+(?:\.\d+)?)/, text),
      exMinVal !== undefined,
      exMaxVal !== undefined
    )
  }
  const unionVals = parseUnionLiterals(text, /\bType\.Union\(\s*\[([\s\S]*)\]\s*\)/, /\bType\.Literal\(\s*["']([^"']+)["']\s*\)/g)
  if (unionVals) return { name, type: "enum", nullable, optional, enumValues: unionVals, line }
  return /\bType\.Boolean\(/.test(text) ? { name, type: "boolean", nullable, optional, line } : undefined
}

const parseValibotField = (name: string, text: string, line: number): FieldSchema | undefined => {
  if (!/\bv\./.test(text)) return undefined
  const optional = /\bv\.(?:optional|nullish)\(/.test(text)
  const nullable = /\bv\.(?:nullable|nullish)\(/.test(text) || /\bv\.null_\(/.test(text)
  if (/\bv\.string\(/.test(text))
    return makeStrField(
      name,
      nullable,
      optional,
      line,
      /v\.email\(/.test(text),
      numMatch(/v\.minLength\(\s*(\d+)\s*\)/, text) ?? (/v\.nonEmpty\(/.test(text) ? 1 : undefined),
      numMatch(/v\.maxLength\(\s*(\d+)\s*\)/, text)
    )
  if (/\bv\.number\(/.test(text))
    return makeNumField(
      name,
      /v\.integer\(/.test(text) ? "integer" : "number",
      nullable,
      optional,
      line,
      numMatch(/v\.minValue\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text),
      numMatch(/v\.maxValue\(\s*(-?\d+(?:\.\d+)?)\s*\)/, text)
    )
  const pickM = /v\.picklist\(\s*\[([^\]]*)\]\s*\)/.exec(text)
  if (pickM) return { name, type: "enum", nullable, optional, enumValues: extractLiterals(pickM[1]!), line }
  const unionVals = parseUnionLiterals(text, /v\.union\(\s*\[([\s\S]*)\]\s*\)/, /v\.literal\(\s*["']([^"']+)["']\s*\)/g)
  if (unionVals) return { name, type: "enum", nullable, optional, enumValues: unionVals, line }
  return /\bv\.boolean\(/.test(text) ? { name, type: "boolean", nullable, optional, line } : undefined
}

export const parseJsonSchemaProps = (ts: TsModule, sf: TsSourceFile, node: TsObj): FieldSchema[] => {
  const propsProp = node.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf).replace(/["']/g, "") === "properties")
  if (!propsProp || !ts.isPropertyAssignment(propsProp) || !ts.isObjectLiteralExpression(propsProp.initializer)) return []
  const reqProp = node.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf).replace(/["']/g, "") === "required")
  const required = new Set<string>()
  if (reqProp && ts.isPropertyAssignment(reqProp) && ts.isArrayLiteralExpression(reqProp.initializer)) {
    for (const el of reqProp.initializer.elements) if (ts.isStringLiteral(el)) required.add(el.text)
  }
  const fields: FieldSchema[] = []
  for (const p of propsProp.initializer.properties) {
    if (!ts.isPropertyAssignment(p) || !ts.isObjectLiteralExpression(p.initializer)) continue
    const name = p.name.getText(sf).replace(/["']/g, "")
    const txt = p.initializer.getText(sf)
    const getNum = (k: string): number | undefined => numMatch(new RegExp(`["']?${k}["']?\\s*:\\s*(-?\\d+(?:\\.\\d+)?)`), txt)
    const typeM = /["']?type["']?\s*:\s*["'](string|number|integer|boolean)["']/.exec(txt)
    const enumM = /["']?enum["']?\s*:\s*\[([^\]]*)\]/.exec(txt)
    const [min, max, minLength, maxLength] = [getNum("minimum"), getNum("maximum"), getNum("minLength"), getNum("maxLength")]
    fields.push({
      name,
      type: enumM ? "enum" : ((typeM?.[1] as "string" | "number" | "integer" | "boolean") ?? "string"),
      nullable: /["']?nullable["']?\s*:\s*true/.test(txt) || /type["']?\s*:\s*\[[^\]]*["']null["']/.test(txt),
      optional: !required.has(name),
      ...(min !== undefined ? { min } : {}),
      ...(max !== undefined ? { max } : {}),
      ...(minLength !== undefined ? { minLength } : {}),
      ...(maxLength !== undefined ? { maxLength } : {}),
      isEmail: /["']?format["']?\s*:\s*["']email["']/.test(txt),
      ...(enumM ? { enumValues: extractLiterals(enumM[1]!) } : {}),
      line: lineOf(sf, p),
    })
  }
  return fields
}

export const parseSchemaObjectCall = (ts: TsModule, sf: TsSourceFile, n: import("typescript").CallExpression, out: Map<string, FieldSchema>): void => {
  if (!ts.isPropertyAccessExpression(n.expression) || !n.arguments[0] || !ts.isObjectLiteralExpression(n.arguments[0])) return
  const callee = n.expression.getText(sf)
  const parser = callee === "z.object" ? parseZodField : callee === "Type.Object" ? parseTypeBoxField : callee === "v.object" ? parseValibotField : undefined
  if (!parser) return
  for (const p of n.arguments[0].properties) {
    if (!ts.isPropertyAssignment(p)) continue
    const f = parser(p.name.getText(sf).replace(/["']/g, ""), p.initializer.getText(sf), lineOf(sf, p))
    if (f) out.set(f.name, f)
  }
}

export const extractModelNum = (model: string | undefined, name: string): number | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+(?:Int|Real)\\s+([^)]*(?:\\([^)]*\\)[^)]*)*)\\)`).exec(model) : null
  if (!m || m[1] === undefined) return undefined
  const expr = m[1].trim()
  const neg = /^\(-\s+(\d+(?:\.\d+)?)\)$/.exec(expr)
  if (neg) return -Number(neg[1])
  const frac = /^\(\/\s+(\d+(?:\.\d+)?)\s+(\d+(?:\.\d+)?)\)$/.exec(expr)
  if (frac) return Number(frac[1]) / Number(frac[2])
  const negFrac = /^\(-\s+\(\/\s+(\d+(?:\.\d+)?)\s+(\d+(?:\.\d+)?)\)\)$/.exec(expr)
  return negFrac ? -Number(negFrac[1]) / Number(negFrac[2]) : Number.isFinite(Number(expr)) ? Number(expr) : undefined
}

export const extractModelString = (model: string | undefined, name: string): string | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+String\\s+"((?:[^"]|"")*)"\\)`).exec(model) : null
  if (!m || m[1] === undefined) return undefined
  const raw = m[1].replace(/""/g, '"')
  return raw.replace(/\\u\{([0-9a-fA-F]+)\}/g, (_, hex: string) => {
    const code = Number.parseInt(hex, 16)
    return code >= 32 && code <= 126 ? String.fromCharCode(code) : "x"
  })
}

export const safeRegexTest = (pattern: string, sample: string): boolean | undefined => {
  try {
    return new RegExp(pattern).test(sample)
  } catch {
    return undefined
  }
}
