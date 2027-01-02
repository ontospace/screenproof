import { forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { Expression, FunctionLikeDeclaration, Identifier, NewExpression, Node } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { buildCfg, type DataflowProgram } from "../ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import { sourceSite } from "./render-ir"
import type { RenderEntry, RenderProof } from "./render-source"
import { functionNode } from "./scope"

/** Resolve an external binding through immutable aliases. A local replacement
 * supplied by project path mapping must use its actual source semantics. */
export const importedMember = async (p: DataflowProgram, raw: Expression, seen = new Set<Node>()): Promise<string | undefined> => {
  const { ts, checker } = p
  const target = unwrapExpr(ts, raw)
  if (seen.has(target)) return
  seen.add(target)
  if (ts.isPropertyAccessExpression(target)) {
    const source = await importedMember(p, target.expression, seen)
    return source?.endsWith(".*") ? source.slice(0, -1) + target.name.text : undefined
  }
  if (!ts.isIdentifier(target)) return
  const decl = (await checker.getSymbolAtLocation(target))?.declarations?.[0]
  if (!decl) return
  if (ts.isVariableDeclaration(decl) && ts.isIdentifier(decl.name) && decl.initializer && ts.isVariableDeclarationList(decl.parent) && decl.parent.flags & ts.NodeFlags.Const)
    return await importedMember(p, decl.initializer, seen)
  const group = ts.isImportSpecifier(decl) ? decl.parent.parent : ts.isNamespaceImport(decl) ? decl.parent : undefined
  if (!group || isTypeOnlyImport(group) || !ts.isImportDeclaration(group.parent)) return
  const source = group.parent.moduleSpecifier
  if (!ts.isStringLiteralLike(source) || p.resolveSourceFile(decl.getSourceFile().fileName, source.text)) return
  if (ts.isImportSpecifier(decl) && !decl.isTypeOnly) return source.text + "." + (decl.propertyName ?? decl.name).text
  return ts.isNamespaceImport(decl) ? source.text + ".*" : undefined
}

const standardDate = async (p: DataflowProgram, id: Identifier) => {
  const decl = (await p.symbolOf(id))?.valueDeclaration
  return id.text === "Date" && (!decl || decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH)
}
export const clockValue = async (p: DataflowProgram, node: Node) => {
  const { ts } = p
  if (ts.isNewExpression(node)) return !node.arguments?.length && ts.isIdentifier(node.expression) && (await standardDate(p, node.expression))
  if (!ts.isCallExpression(node)) return false
  const target = unwrapExpr(ts, node.expression)
  return (
    !node.arguments.length &&
    ts.isPropertyAccessExpression(target) &&
    target.name.text === "now" &&
    ts.isIdentifier(target.expression) &&
    (await standardDate(p, target.expression))
  )
}

const Fallthrough = 1,
  Image = 2,
  Unknown = 4
/** The output domain describes successful completions only. A throwing
 * initializer, rejected request or failed constructor produces no returned
 * markup. A direct standard ImageResponse is a non-thenable response whose
 * JSX argument is consumed in the image renderer. */
const returnedImages = async (p: DataflowProgram, fn: FunctionLikeDeclaration) => {
  const { ts } = p
  if (!fn.body || fn.asteriskToken) return
  const graph = await buildCfg(p, fn)
  const sites = new Set<NewExpression>()
  const shape = async (raw: Expression): Promise<number> => {
    const expr = unwrapExpr(ts, raw)
    if (ts.isAwaitExpression(expr)) return await shape(expr.expression)
    if (ts.isConditionalExpression(expr)) {
      const cond = await p.isKnownConstantBool(expr.condition)
      return (cond === false ? 0 : await shape(expr.whenTrue)) | (cond === true ? 0 : await shape(expr.whenFalse))
    }
    if (ts.isNewExpression(expr) && (await importedMember(p, expr.expression)) === "next/og.ImageResponse") {
      sites.add(expr)
      return Image
    }
    return Unknown
  }
  // May analysis. Join all return alternatives, including fallthrough. The
  // three-bit domain is finite, so no unrolling or iteration limit is needed.
  const work = new Set([graph.entryId])
  const states = new Map([[graph.entryId, Fallthrough]])
  let outcomes = 0
  for (const id of work) {
    work.delete(id)
    const block = graph.blocks[id]!
    if (block.inTry) return
    let state = states.get(id)!
    for (const op of block.ops) {
      if (op.kind === "unmodeled") return
      if (op.kind === "return") state = op.expr ? await shape(op.expr) : Unknown
    }
    if (block.isExit) outcomes |= state
    for (const edge of block.succs) {
      const old = states.get(edge.to) ?? 0
      if ((old | state) !== old) {
        states.set(edge.to, old | state)
        work.add(edge.to)
      }
    }
  }
  if (outcomes !== Image || !sites.size) return
  return { sites, blocks: states.size }
}

export const serverImageOutput = async (p: DataflowProgram, entry: RenderEntry, ruleId: string, file: string, digest: string): Promise<RenderProof[] | undefined> => {
  const { ts } = p
  const node = ts.isVariableDeclaration(entry.node) && entry.node.initializer ? unwrapExpr(ts, entry.node.initializer) : entry.node
  if (!functionNode({ program: p }, node)) return
  const imported = node
    .getSourceFile()
    .statements.some((stmt) => ts.isImportDeclaration(stmt) && ts.isStringLiteralLike(stmt.moduleSpecifier) && stmt.moduleSpecifier.text === "next/og")
  if (!imported) return
  const response = await returnedImages(p, node)
  if (!response) return
  const claims: RenderProof[] = []
  for (const creation of response.sites) {
    const sites: Node[] = []
    const visit = async (child: Node) => {
      if (ts.isFunctionLike(child) || ts.isClassLike(child)) return
      if (await clockValue(p, child)) sites.push(child)
      await forEachChildAsync(child, visit)
    }
    if (creation.arguments?.[0]) await visit(creation.arguments[0])
    if (!sites.length) sites.push(creation)
    for (const at of sites) {
      const line = sourceSite(at).line
      claims.push({
        ruleId,
        subject: file + ":" + line + " (" + entry.name + ")",
        level: "static-ir-proved",
        property: "Every normal return is a server ImageResponse. Its image markup is not returned as a hydratable React tree.",
        detail:
          "Resolved next/og.ImageResponse at line " +
          sourceSite(creation).line +
          " across " +
          response.blocks +
          " reachable CFG blocks. This checks the return channel only, assuming the standard unmodified Next.js image renderer (" +
          digest +
          ").",
      })
    }
  }
  return claims
}
