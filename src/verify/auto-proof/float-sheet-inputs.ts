// Header probes for typed SheetJS exports. Equality operands, string
// suffixes and dictionaries supply candidate text only. A hit has to
// traverse the real reader, header parser and every earlier validation.
import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../ast-utils"
import { parameters } from "./float-functions"
import type { FloatModel, Fn } from "./float-model"

const workbook = async (m: FloatModel, fn: Fn) => {
  const { ts, prog } = m
  const [input, ...others] = parameters(ts, fn)
  const type = input?.type
  if (!type || input.dotDotDotToken || others.length || !ts.isTypeReferenceNode(type)) return false
  const name = type.typeName
  const qualified = ts.isQualifiedName(name)
  const binding = qualified ? name.left : name
  if (!ts.isIdentifier(binding) || (qualified && name.right.text !== "WorkBook")) return false
  const symbol = await prog.checker.getSymbolAtLocation(binding)
  return (
    symbol?.declarations?.some((d) => {
      const owner =
        ts.isNamespaceImport(d) && qualified
          ? d.parent.parent
          : ts.isImportSpecifier(d) && !qualified && (d.propertyName ?? d.name).text === "WorkBook"
            ? d.parent.parent.parent
            : undefined
      if (!owner || !ts.isImportDeclaration(owner)) return false
      const spec = owner.moduleSpecifier
      return ts.isStringLiteralLike(spec) && spec.text === "xlsx" && !prog.resolveSourceFile(d.getSourceFile().fileName, spec.text)
    }) === true
  )
}
const base = (m: FloatModel, operand: TsExpression) => {
  const t = m.ts
  let item = unwrapExpr(t, operand)
  let trimmed = false
  while (
    t.isCallExpression(item) &&
    !item.arguments.length &&
    t.isPropertyAccessExpression(item.expression) &&
    ["trim", "toLowerCase", "toUpperCase"].includes(item.expression.name.text)
  ) {
    trimmed ||= item.expression.name.text === "trim"
    item = unwrapExpr(t, item.expression.expression)
  }
  return { item, trimmed }
}
const headerText = async (m: FloatModel, sources: readonly TsSourceFile[]) => {
  const { ts: t } = m
  let first: string | undefined, fallback: string | undefined
  let tokens: string[] = []
  const suffixes = new Set<string>()

  for (const file of sources) {
    // A string lookup table often contains valid column values. Prefer
    // its distinct fixed points so a normalization pass retains the text.
    for (const stmt of file.statements) {
      if (!t.isVariableStatement(stmt) || !(stmt.declarationList.flags & t.NodeFlags.Const)) continue
      for (const d of stmt.declarationList.declarations) {
        if (!d.initializer) continue
        const expr = unwrapExpr(t, d.initializer)
        if (t.isStringLiteralLike(expr)) {
          const [prefix, word, ...rest] = expr.text.trim().split(" ")
          if (prefix && word && !rest.length && /^\p{P}+$/u.test(prefix)) suffixes.add(expr.text.trim())
        }
        if (!t.isObjectLiteralExpression(expr)) continue
        const values = new Set<string>()
        for (const x of expr.properties) {
          if (!t.isPropertyAssignment(x) || !(t.isIdentifier(x.name) || t.isStringLiteralLike(x.name)) || !t.isStringLiteralLike(x.initializer)) continue
          if (x.name.text === x.initializer.text) values.add(x.initializer.text)
        }
        if (values.size > tokens.length) tokens = [...values]
      }
    }
    if (!file.imports.some((node) => t.isStringLiteralLike(node) && node.text === "xlsx")) continue
    const visit = async (node: TsNode): Promise<void> => {
      if (m.opts.signal?.aborted || t.isTypeNode(node)) return
      if (t.isBinaryExpression(node) && [t.SyntaxKind.EqualsEqualsEqualsToken, t.SyntaxKind.ExclamationEqualsEqualsToken].includes(node.operatorToken.kind)) {
        for (const [a, b] of [
          [node.left, node.right],
          [node.right, node.left],
        ] as const) {
          const input = base(m, a)
          if (!input.trimmed || !t.isIdentifier(input.item)) continue
          const { item } = base(m, b)
          if (t.isStringLiteralLike(item) && item.text) fallback ??= item.text
          if (!t.isIdentifier(item)) continue
          const d = (await m.prog.symbolOf(item))?.valueDeclaration
          if (d && t.isVariableDeclaration(d) && d.initializer && t.isStringLiteralLike(d.initializer) && d.initializer.text) first ??= d.initializer.text
        }
      }
      await forEachChildAsync(node, visit)
    }
    await visit(file)
  }

  return { field: first ?? fallback ?? "A", suffix: suffixes.values().next().value ?? "", left: tokens[0] ?? "B", right: tokens[1] ?? "C" }
}
export const sheetInputs = async function* (m: FloatModel, fn: Fn, sources: readonly TsSourceFile[]) {
  if (!(await workbook(m, fn))) return
  const { field, suffix, left, right } = await headerText(m, sources)
  const marked = suffix ? left + " " + suffix : left
  const rows = [
    [field, marked],
    [field, marked, right],
  ]
  if (suffix) rows.push([field, suffix])
  for (const values of rows) {
    const row = values.map((v) => ({ t: "s", v, w: v }))
    const sheet = { "!ref": "A1:" + String.fromCharCode(64 + row.length) + "1", "!data": [row] }
    yield [{ SheetNames: ["Sheet1"], Sheets: { Sheet1: sheet } }]
  }
}
