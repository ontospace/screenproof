// Abstract values used to resolve calls in a frame. Keep track of the
// factory that supplied a callback through ordinary returns, record
// projection, immutable aliases and the value slot of React.useMemo.
import { everyAsync } from "../../../lang/ts/async"
import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { Node, Expression, FunctionLikeDeclaration, BindingName } from "../../../lang/ts"
import type { DataflowProgram } from "../../ts-dataflow"
import { SYNTHETIC_LIB_PATH } from "../../ts-dataflow/lib-source"
import { unwrapExpr } from "../../ast-utils"

export type Origin =
  | "date"
  | "formatter"
  | "array"
  | "number-api"
  | "date-api"
  | "intl"
  | "memo"
  | "other"
  | { kind: "closure"; fn: FunctionLikeDeclaration }
  | { kind: "fields"; values: ReadonlyMap<string, Origin> }

export const simpleBinding = (p: DataflowProgram, n: BindingName): boolean => {
  const { ts } = p
  return (
    ts.isIdentifier(n) ||
    (ts.isObjectBindingPattern(n) &&
      n.elements.every((e) => !e.dotDotDotToken && !e.initializer && (!e.propertyName || ts.isIdentifier(e.propertyName)) && simpleBinding(p, e.name!)))
  )
}

export const updaterValues = (p: DataflowProgram) => {
  const { ts, checker } = p
  const abstract = new Map<Node, Origin>()
  const memo = async (n: Node, run: () => Origin | Promise<Origin>): Promise<Origin> => {
    const known = abstract.get(n)
    if (known) return known
    abstract.set(n, "other")
    const result = await run()
    abstract.set(n, result)
    return result
  }
  const results = new Map<FunctionLikeDeclaration, Origin>()
  const after = async (callee: Origin): Promise<Origin> => {
    if (typeof callee === "string" || callee.kind !== "closure") return "other"
    const fn = callee.fn
    const known = results.get(fn)
    if (known) return known
    results.set(fn, "other")
    const project = async (): Promise<Origin> => {
      const body = fn.body
      if (!body || fn.asteriskToken || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) return "other"
      if (!ts.isBlock(body)) return await origin(body)
      // Join each normal exit. A path falling off the end returns
      // undefined. Throws cannot supply the caller with a value.
      const exits = new Set<Origin>()
      const fallthrough = async (stmt: import("../../../lang/ts").Statement): Promise<boolean> => {
        if (ts.isBlock(stmt)) return await everyAsync(stmt.statements, fallthrough)
        if (ts.isIfStatement(stmt)) {
          const yes = await fallthrough(stmt.thenStatement)
          const no = !stmt.elseStatement || (await fallthrough(stmt.elseStatement))
          return yes || no
        }
        if (ts.isThrowStatement(stmt)) return false
        if (ts.isReturnStatement(stmt)) {
          exits.add(stmt.expression ? await origin(stmt.expression) : "other")
          return false
        }
        if (!ts.isVariableStatement(stmt) && !ts.isExpressionStatement(stmt) && !ts.isEmptyStatement(stmt)) exits.add("other")
        return true
      }
      return !(await fallthrough(body)) && exits.size === 1 ? [...exits][0]! : "other"
    }
    const result = await project()
    results.set(fn, result)
    return result
  }
  const bound = async (d: Node | undefined): Promise<Origin> => {
    if (!d) return "other"
    if (ts.isImportSpecifier(d)) {
      const top = d.parent.parent.parent
      if (
        ts.isImportDeclaration(top) &&
        ts.isStringLiteral(top.moduleSpecifier) &&
        top.moduleSpecifier.text === "react" &&
        !d.isTypeOnly &&
        !isTypeOnlyImport(top.importClause) &&
        (d.propertyName ?? d.name).text === "useMemo" &&
        !p.resolveSourceFile(top.getSourceFile().fileName, "react")
      )
        return "memo"
    }
    if (ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && d.parent.flags & ts.NodeFlags.Const && d.initializer) {
      const result = await origin(d.initializer)
      // A record held through a name can escape or have a field reassigned.
      if (typeof result === "object" && result.kind === "fields" && !ts.isObjectBindingPattern(d.name)) return "other"
      return result
    }
    if (ts.isBindingElement(d) && ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken && !d.initializer) {
      const record = await bound(d.parent.parent)
      const key = d.propertyName ?? d.name!
      if (typeof record === "object" && record.kind === "fields" && ts.isIdentifier(key)) return record.values.get(key.text) ?? "other"
    }
    if (
      (ts.isParameter(d) || ts.isPropertySignature(d)) &&
      d.type &&
      ts.isTypeReferenceNode(d.type) &&
      ts.isIdentifier(d.type.typeName) &&
      d.type.typeName.text === "Date" &&
      !(await p.symbolOf(d.type.typeName))?.declarations?.length
    )
      return "date"
    return "other"
  }
  const origin = async (raw: Expression): Promise<Origin> => {
    const n = unwrapExpr(ts, raw)
    return await memo(n, async () => {
      if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return { kind: "closure", fn: n }
      if (ts.isIdentifier(n)) {
        const decl = (await checker.getSymbolAtLocation(n))?.declarations?.[0]
        if (!decl || decl.getSourceFile().fileName === SYNTHETIC_LIB_PATH) {
          if (n.text === "Date") return "date-api"
          if (n.text === "Intl") return "intl"
          if (n.text === "Number") return "number-api"
        }
        const local = await bound(decl)
        if (local !== "other") return local
        const actual = (await p.symbolOf(n))?.valueDeclaration
        if (actual && actual !== decl) return await bound(actual)
      }
      if (ts.isPropertyAccessExpression(n)) {
        const binding = (await p.symbolOf(n.name))?.declarations?.[0]
        if (binding && ts.isPropertySignature(binding)) return await bound(binding)
      }
      if (ts.isConditionalExpression(n)) {
        const choice = await origin(n.whenTrue)
        return (await origin(n.whenFalse)) === choice ? choice : "other"
      }
      if (ts.isObjectLiteralExpression(n)) {
        const values = new Map<string, Origin>()
        for (const field of n.properties) {
          if (ts.isShorthandPropertyAssignment(field) && !field.objectAssignmentInitializer) {
            values.set(field.name.text, await bound((await checker.getShorthandAssignmentValueSymbol(field))?.valueDeclaration))
          } else if (ts.isPropertyAssignment(field) && ts.isIdentifier(field.name) && field.name.text !== "__proto__") {
            values.set(field.name.text, await origin(field.initializer))
          } else return "other"
        }
        return { kind: "fields", values }
      }
      if (ts.isNewExpression(n)) {
        const ctor = unwrapExpr(ts, n.expression)
        if ((await origin(ctor)) === "date-api") return "date"
        if (ts.isPropertyAccessExpression(ctor) && ctor.name.text === "DateTimeFormat" && (await origin(ctor.expression)) === "intl") return "formatter"
      }
      if (ts.isCallExpression(n)) {
        const callee = await origin(n.expression)
        if (callee === "memo" && n.arguments[0]) return await after(await origin(n.arguments[0]))
        const target = unwrapExpr(ts, n.expression)
        if (ts.isPropertyAccessExpression(target) && target.name.text === "formatToParts" && (await origin(target.expression)) === "formatter") return "array"
        const result = await after(callee)
        if (result !== "other") return result
      }
      const type = await checker.getTypeAtLocation(n)
      if ((await checker.isArrayType(type)) || (await checker.isTupleType(type))) return "array"
      return "other"
    })
  }
  return origin
}
