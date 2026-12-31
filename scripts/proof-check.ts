// lemmascript-exempt(build-script): Enforce sorted LemmaScript-files.txt, zero assume/verify escapes, valid exemptions, and exempt branch-count ratchet.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import ts from "typescript"

const ROOT = resolve(import.meta.dir, "..")
const LIST_FILE = "LemmaScript-files.txt"
const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".screenproof-cache", ".cache", ".claude", "fixtures"])
const EXEMPT_RE = /^\/\/\s*lemmascript-exempt\((ui-render|io-adapter|framework-route|build-script|test-harness|vendored)\):\s*\S/
const MAX_BRANCHES_PER_EXEMPT_FN = 3
const MAX_EXEMPT_BRANCH_VIOLATIONS = 971

const isFunctionNode = (node: ts.Node): node is ts.FunctionLikeDeclarationBase =>
  ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)

const isBranchNode = (node: ts.Node): boolean =>
  ts.isIfStatement(node) ||
  ts.isConditionalExpression(node) ||
  ts.isCaseClause(node) ||
  ts.isForStatement(node) ||
  ts.isForInStatement(node) ||
  ts.isForOfStatement(node) ||
  ts.isWhileStatement(node) ||
  ts.isDoStatement(node) ||
  ts.isCatchClause(node) ||
  (ts.isBinaryExpression(node) &&
    (node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
      node.operatorToken.kind === ts.SyntaxKind.BarBarToken ||
      node.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken))

const countBranchesInBody = (body: ts.Node): number => {
  let count = 0
  const visit = (node: ts.Node): void => {
    if (isFunctionNode(node)) return
    if (isBranchNode(node)) count += 1
    ts.forEachChild(node, visit)
  }
  visit(body)
  return count
}

const countOverBudgetFunctions = (rel: string, text: string): number => {
  const kind = rel.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
  const sf = ts.createSourceFile(rel, text, ts.ScriptTarget.Latest, true, kind)
  let over = 0
  const visit = (node: ts.Node): void => {
    if (isFunctionNode(node) && node.body !== undefined && countBranchesInBody(node.body) > MAX_BRANCHES_PER_EXEMPT_FN) {
      over += 1
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return over
}

const walkTs = (dir: string, out: string[]): void => {
  if (!existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walkTs(join(dir, entry.name), out)
      continue
    }
    if ((entry.name.endsWith(".ts") || entry.name.endsWith(".tsx")) && !entry.name.endsWith(".d.ts")) out.push(join(dir, entry.name))
  }
}

const checkListOrder = (listed: readonly string[], errors: string[]): void => {
  const seen = new Set<string>()
  for (let i = 0; i < listed.length; i += 1) {
    const item = listed[i] ?? ""
    if (seen.has(item)) errors.push(`${LIST_FILE}: duplicate entry ${item}`)
    seen.add(item)
    if (i > 0 && (listed[i - 1] ?? "").localeCompare(item) > 0) errors.push(`${LIST_FILE}: unsorted near ${item}`)
  }
}

const checkListedFile = (rel: string, errors: string[]): void => {
  const abs = join(ROOT, rel)
  if (!existsSync(abs)) {
    errors.push(`${rel}: listed in ${LIST_FILE} but missing`)
    return
  }
  const text = readFileSync(abs, "utf8")
  if (!text.includes("//@")) errors.push(`${rel}: missing //@ contracts`)
  if (/\/\/@\s*(assume|verify)\b/.test(text)) errors.push(`${rel}: forbidden //@ assume or //@ verify`)
  if (/\/\/\s*lemmascript-exempt/.test(text)) errors.push(`${rel}: listed module must not carry lemmascript-exempt`)
}

const run = (): number => {
  const listed = readFileSync(join(ROOT, LIST_FILE), "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith("#"))
  const errors: string[] = []
  checkListOrder(listed, errors)
  for (const rel of listed) checkListedFile(rel, errors)
  const listedSet = new Set(listed)
  const all: string[] = []
  walkTs(join(ROOT, "src"), all)
  walkTs(join(ROOT, "scripts"), all)
  let exempt = 0
  let overBudgetFunctions = 0
  let overBudgetFiles = 0
  const offenders: Array<{ readonly rel: string; readonly count: number }> = []
  for (const abs of all) {
    const rel = relative(ROOT, abs).replaceAll("\\", "/")
    if (listedSet.has(rel)) continue
    const text = readFileSync(abs, "utf8")
    const head = text.split(/\r?\n/).slice(0, 10)
    if (!head.some((l) => EXEMPT_RE.test(l.trim()))) {
      errors.push(`${rel}: missing ${LIST_FILE} entry or valid exemption`)
      continue
    }
    exempt += 1
    const fileOver = countOverBudgetFunctions(rel, text)
    if (fileOver > 0) {
      overBudgetFunctions += fileOver
      overBudgetFiles += 1
      offenders.push({ rel, count: fileOver })
    }
  }
  if (overBudgetFunctions > MAX_EXEMPT_BRANCH_VIOLATIONS) {
    offenders.sort((a, b) => b.count - a.count)
    const top = offenders
      .slice(0, 5)
      .map((o) => `${o.rel}(${o.count})`)
      .join(", ")
    errors.push(
      `exempt branch ratchet exceeded: ${overBudgetFunctions} functions > ${MAX_BRANCHES_PER_EXEMPT_FN} branches (baseline max ${MAX_EXEMPT_BRANCH_VIOLATIONS}; top: ${top})`
    )
  }
  if (errors.length > 0) {
    for (const err of errors) console.error(`proof:check: ${err}`)
    return 1
  }
  console.log(
    `proof:check: ${listed.length} proved, ${exempt} exempt, overBudgetFunctions=${overBudgetFunctions}/${MAX_EXEMPT_BRANCH_VIOLATIONS} across ${overBudgetFiles} files, 0 errors`
  )
  return 0
}

process.exit(run())
