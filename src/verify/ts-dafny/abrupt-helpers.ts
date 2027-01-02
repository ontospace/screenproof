import { heritageExpression } from "../../lang/ts"
import { unwrapExpr, type TsExpression, type TsModule, type TsSourceFile, type TsNode } from "../ast-utils"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import type { createIntrinsicResolver } from "./intrinsic-bindings"
import type { FnNode } from "./lower-stmt-decls"
import { declarationKey } from "./module-symbols"

type Resolver = ReturnType<typeof createIntrinsicResolver>
type Class = import("../../lang/ts").ClassDeclaration
type Parameter = import("../../lang/ts").ParameterDeclaration
type Type = import("../../lang/ts").TypeNode

const primitive = (ts: TsModule, type: Type): boolean => {
  if (ts.isUnionTypeNode(type)) return type.types.every((t) => primitive(ts, t))
  if (ts.isLiteralTypeNode(type)) return ts.isStringLiteral(type.literal) || ts.isNumericLiteral(type.literal)
  return type.kind === ts.SyntaxKind.StringKeyword || type.kind === ts.SyntaxKind.NumberKeyword || type.kind === ts.SyntaxKind.BooleanKeyword
}

const parameters = (ts: TsModule, params: readonly Parameter[]): Set<string> | undefined => {
  const names = new Set<string>()
  for (const p of params) {
    if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken || !p.type || !primitive(ts, p.type)) return
    if (p.modifiers?.some((m) => m.kind !== ts.SyntaxKind.ReadonlyKeyword)) return
    names.add(p.name.text)
  }
  return names
}

// A throw is a control transfer, not permission to erase the evaluation of
// its operand. Only discard a pure primitive expression or a fresh error
// whose construction terminates without touching any observable location.
const pure = (ts: TsModule, e: TsExpression, names: ReadonlySet<string>): boolean => {
  if (ts.isIdentifier(e)) return names.has(e.text)
  if (ts.isStringLiteral(e) || ts.isNumericLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return true
  return ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.PlusToken && pure(ts, e.left, names) && pure(ts, e.right, names)
}

const builtin = async (ts: TsModule, e: TsNode, resolver: Resolver) => {
  if (!ts.isIdentifier(e) || !resolver.builtinError(e.text)) return false
  const sym = await resolver.sourceBinding(e)
  return !sym || !!sym.declarations?.every((d) => d.getSourceFile().fileName === SYNTHETIC_LIB_PATH)
}

// Direct throws in a contract may allocate a standard error, but cannot
// evaluate user code while constructing it. A reference to a shadowed
// constructor is not the global Error intrinsic.
export const simpleThrow = async (ts: TsModule, operand: TsExpression, resolver: Resolver): Promise<boolean> => {
  const expr = unwrapExpr(ts, operand)
  const none = new Set<string>()
  if (pure(ts, expr, none)) return true
  return (
    ts.isNewExpression(expr) && (expr.arguments?.length ?? 0) <= 1 && (expr.arguments ?? []).every((arg) => pure(ts, arg, none)) && (await builtin(ts, expr.expression, resolver))
  )
}

const errorClass = async (ts: TsModule, cls: Class, resolver: Resolver): Promise<boolean> => {
  const base = cls.heritageClauses?.[0]
  if (!base || base.token !== ts.SyntaxKind.ExtendsKeyword || base.types.length !== 1 || !(await builtin(ts, heritageExpression(base.types[0]!), resolver))) return false
  if (cls.modifiers?.some((m) => m.kind !== ts.SyntaxKind.ExportKeyword && m.kind !== ts.SyntaxKind.DefaultKeyword)) return false
  for (const member of cls.members) {
    if (ts.isPropertyDeclaration(member) && ts.isIdentifier(member.name)) {
      if (member.modifiers?.some((m) => m.kind !== ts.SyntaxKind.ReadonlyKeyword) || !member.initializer || !pure(ts, member.initializer, new Set())) return false
      continue
    }
    if (!ts.isConstructorDeclaration(member) || !member.body || member.modifiers?.length) return false
    const locals = parameters(ts, member.parameters)
    const [first, ...rest] = member.body.statements
    if (!locals || !first || !ts.isExpressionStatement(first)) return false
    const call = first.expression
    if (!ts.isCallExpression(call) || call.expression.kind !== ts.SyntaxKind.SuperKeyword || call.arguments.length > 1 || !call.arguments.every((v) => pure(ts, v, locals)))
      return false
    for (const stmt of rest) {
      if (!ts.isExpressionStatement(stmt) || !ts.isBinaryExpression(stmt.expression)) return false
      const { left, right, operatorToken } = stmt.expression
      if (operatorToken.kind !== ts.SyntaxKind.EqualsToken || !ts.isPropertyAccessExpression(left) || left.expression.kind !== ts.SyntaxKind.ThisKeyword) return false
      if (left.name.text !== "name" || !pure(ts, right, locals)) return false
    }
  }
  return true
}

/** A helper is eligible only if its entire body is a throw. Resolve a
 * user-defined constructor by declaration site, including imported aliases.
 * Rebinding an error class or invoking arbitrary code remains unsupported. */
export const abruptHelper = (ts: TsModule, sources: readonly TsSourceFile[], resolver: Resolver, writes: ReadonlySet<string>) => {
  const classes = new Map(sources.flatMap((sf) => sf.statements.filter(ts.isClassDeclaration).map((c) => [declarationKey(c), c] as const)))
  return async (fn: FnNode): Promise<boolean> => {
    if (
      !fn.body ||
      !ts.isBlock(fn.body) ||
      fn.body.statements.length !== 1 ||
      fn.typeParameters ||
      fn.asteriskToken ||
      fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
    )
      return false
    const stmt = fn.body.statements[0]!
    if (!ts.isThrowStatement(stmt)) return false
    const names = parameters(ts, fn.parameters)
    if (!names) return false
    const expr = unwrapExpr(ts, stmt.expression)
    if (pure(ts, expr, names)) return true
    if (!ts.isNewExpression(expr) || !ts.isIdentifier(expr.expression) || expr.arguments?.some((arg) => !pure(ts, arg, names))) return false
    if (await builtin(ts, expr.expression, resolver)) return (expr.arguments?.length ?? 0) <= 1
    const key = await resolver.symbols.expression(expr.expression)
    const cls = key && !writes.has(key) ? classes.get(key) : undefined
    return !!cls && (await errorClass(ts, cls, resolver))
  }
}
