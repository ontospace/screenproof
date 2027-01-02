import { flatMapAsync, forEachAsync, mapAsync, reduceAsync } from "../lang/ts/async"
import { isTypeOnlyImport } from "../lang/ts/compat"
import { unwrapExpr, type TsExpression, type TsNode } from "./ast-utils"
import { reactiveOperationOf, reactiveNewOperationOf, reactiveParameterContract } from "./symbolic-reactive-operations"
import type { ReactiveBindings } from "./symbolic-reactive-bindings"
import { atom, opaque, type Binary, type ReactiveFunction, type ReactiveStatement, type Term, type Unary } from "./symbolic-reactive-program"

type Fn = import("../lang/ts").FunctionLikeDeclaration
type Call = import("../lang/ts").CallExpression
type Statement = import("../lang/ts").Statement

interface LoweringHost {
  readonly bindings: ReactiveBindings
  readonly read: (expr: TsExpression) => Promise<{ readonly id: string; readonly kind: "signal" | "derive" } | undefined>
  readonly write: (expr: TsExpression) => Promise<string | undefined>
  readonly signalCall: (call: Call) => Promise<{ readonly id: string; readonly fnArg: boolean } | undefined>
  readonly shared: (expr: TsExpression) => Promise<string | undefined>
  readonly external: (expr: TsExpression) => Promise<string | undefined>
}

const BINARY = new Set<string>(["+", "-", "*", "/", "%", "**", "<", "<=", ">", ">=", "===", "!==", "==", "!=", "&&", "||", "??", "&", "|", "^", "<<", ">>", ">>>", ","])
const INTRINSICS = new Map<string, ReadonlySet<string>>([
  ["Object", new Set(["is", "getPrototypeOf"])],
  ["Array", new Set(["isArray"])],
  ["Number", new Set(["isNaN", "isFinite"])],
  ["Math", new Set(["abs", "min", "max", "round"])],
])
const PURE_CALLBACK_BUILTINS = new Set<string>(["encodeURIComponent", "Boolean", "Number", "String"])
const ARRAY_MUTATORS = new Set(["push", "pop", "shift", "unshift", "reverse", "splice", "sort", "fill", "copyWithin"])
const UNTRACK = new Set(["untrack", "untracked", "pauseTracking"])

export const makeReactiveLowerer = (host: LoweringHost) => {
  const { bindings } = host
  const { ts } = bindings
  const active = new Set<TsNode>()
  // Retain source identity separately from the serializable instructions.
  // A property call evaluates its receiver even when its callee is opaque.
  const origins = new WeakMap<Term, TsExpression>()
  const receivers = new WeakMap<Term, Term>()
  const reason = (n: TsNode, what: string): string => `${what} at line ${bindings.sf.getLineAndCharacterOfPosition(n.getStart()).line + 1}`
  const keyOf = async (n: TsNode) => await bindings.key(n)
  const localSlot = async (expr: TsExpression): Promise<string | undefined> => {
    if (!ts.isIdentifier(expr)) return undefined
    const decl = await bindings.declaration(expr)
    if (!decl || (!ts.isVariableDeclaration(decl) && !ts.isParameter(decl) && !ts.isBindingElement(decl))) return undefined
    for (let parent: TsNode | undefined = decl.parent; parent; parent = parent.parent) if (active.has(parent)) return await keyOf(expr)
    return undefined
  }

  const lowerFunction = async (fn: Fn): Promise<ReactiveFunction> => {
    if (fn.body === undefined || active.has(fn) || active.size >= 12) {
      return { params: [], body: [{ kind: "expr", value: opaque(reason(fn, "Unknown or recursive callback")) }] }
    }
    active.add(fn)
    const params: string[] = []
    const paramTypes: NonNullable<ReactiveFunction["paramTypes"]>[number][] = []
    const parameterSetup: ReactiveStatement[] = []
    for (const param of fn.parameters) {
      const id = (await keyOf(param.name)) ?? `param@${param.pos}`
      params.push(id)
      const type = await bindings.program.checker.getTypeAtLocation(param.name)
      paramTypes.push(
        (await reactiveParameterContract(bindings, param)) ??
          ((type.flags & ts.TypeFlags.NumberLike) !== 0 ? "number" : (type.flags & ts.TypeFlags.BooleanLike) !== 0 ? "boolean" : "unknown")
      )
      if (param.dotDotDotToken !== undefined || param.initializer !== undefined) {
        parameterSetup.push({ kind: "expr", value: opaque(reason(param, "Rest or default callback parameter")) })
      }
      if (!ts.isIdentifier(param.name)) parameterSetup.push(...(await bindLocal(param.name, { kind: "slot", id })))
      else if (bindings.framework === "angular" && ts.isParameterPropertyDeclaration(param, fn)) {
        // TS parameter properties initialize the instance slot from the argument.
        // The two bindings can subsequently be assigned independently.
        parameterSetup.push({ kind: "expr", value: { kind: "assign", signal: false, shared: true, id, value: { kind: "slot", id } } })
      }
    }
    const body: readonly ReactiveStatement[] = ts.isBlock(fn.body) ? await lowerStatements(fn.body.statements) : [{ kind: "return", value: await expression(fn.body) }]
    active.delete(fn)
    return { params, paramTypes, async: fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false, body: [...parameterSetup, ...body] }
  }

  const bindLocal = async (binding: import("../lang/ts").BindingName, value: Term): Promise<ReactiveStatement[]> => {
    if (ts.isIdentifier(binding)) return [{ kind: "local", id: (await keyOf(binding)) ?? `local@${binding.pos}`, value }]
    const id = `pattern@${binding.pos}`
    const setup: ReactiveStatement[] = [{ kind: "local", id, value }]
    await forEachAsync(binding.elements, async (element, index) => {
      if (ts.isOmittedExpression(element)) return
      if (element.dotDotDotToken || element.initializer || (element.propertyName && ts.isComputedPropertyName(element.propertyName))) {
        setup.push({ kind: "expr", value: opaque(reason(element, "Computed, rest, or default destructured binding")) })
        return
      }
      const member = element.propertyName?.getText() ?? (ts.isArrayBindingPattern(binding) ? String(index) : ts.isIdentifier(element.name!) ? element.name!.text : "")
      setup.push(...(await bindLocal(element.name!, { kind: "property", object: { kind: "slot", id }, key: atom(member) })))
    })
    return setup
  }

  const lowerStatements = async (statements: readonly Statement[]): Promise<ReactiveStatement[]> => await flatMapAsync(statements, statement)
  const statement = async (node: Statement): Promise<readonly ReactiveStatement[]> => {
    if (ts.isBlock(node)) return await lowerStatements(node.statements)
    if (ts.isBreakStatement(node) && !node.label) return [{ kind: "break" }]
    if (ts.isExpressionStatement(node)) return [{ kind: "expr", value: await expression(node.expression) }]
    if (ts.isReturnStatement(node) || ts.isThrowStatement(node))
      return [{ kind: ts.isReturnStatement(node) ? "return" : "throw", value: node.expression ? await expression(node.expression) : atom(undefined) }]
    if (ts.isVariableStatement(node))
      return await flatMapAsync(node.declarationList.declarations, async (d) => await bindLocal(d.name, d.initializer ? await expression(d.initializer) : atom(undefined)))
    if (ts.isIfStatement(node))
      return [{ kind: "if", test: await expression(node.expression), yes: await statement(node.thenStatement), no: node.elseStatement ? await statement(node.elseStatement) : [] }]
    if (ts.isWhileStatement(node)) return [{ kind: "loop", test: await expression(node.expression), body: await statement(node.statement), after: [] }]
    if (ts.isForStatement(node)) {
      const init =
        node.initializer === undefined
          ? []
          : ts.isVariableDeclarationList(node.initializer)
            ? await flatMapAsync(node.initializer.declarations, async (d) => await bindLocal(d.name, d.initializer ? await expression(d.initializer) : atom(undefined)))
            : [{ kind: "expr" as const, value: await expression(node.initializer) }]
      return [
        ...init,
        {
          kind: "loop",
          test: node.condition === undefined ? atom(true) : await expression(node.condition),
          body: await statement(node.statement),
          after: node.incrementor === undefined ? [] : [{ kind: "expr", value: await expression(node.incrementor) }],
        },
      ]
    }
    if (ts.isTryStatement(node)) {
      const catcher = node.catchClause
      const binding = catcher?.variableDeclaration
      if (binding !== undefined && !ts.isIdentifier(binding.name)) return [{ kind: "expr", value: opaque(reason(node, "Destructured catch binding")) }]
      const catchId = binding !== undefined ? await keyOf(binding.name) : undefined
      return [
        {
          kind: "try",
          body: await lowerStatements(node.tryBlock.statements),
          ...(catcher !== undefined ? { catchBody: await lowerStatements(catcher.block.statements) } : {}),
          ...(catchId !== undefined ? { catchId } : {}),
          ...(node.finallyBlock !== undefined ? { finallyBody: await lowerStatements(node.finallyBlock.statements) } : {}),
        },
      ]
    }
    if (ts.isFunctionDeclaration(node) || ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node) || ts.isEmptyStatement(node)) return []
    return [{ kind: "expr", value: opaque(reason(node, `Unsupported ${ts.SyntaxKind[node.kind]}`)) }]
  }

  const targetOf = async (left: TsExpression): Promise<{ id: string; signal: boolean; shared?: boolean } | undefined> => {
    const id = await host.write(left)
    if (id !== undefined) return { id, signal: true }
    const local = await localSlot(left)
    if (local !== undefined) return { id: local, signal: false }
    const shared = await host.shared(left)
    return shared !== undefined ? { id: shared, signal: false, shared: true } : undefined
  }

  const lowerBinary = async (n: import("../lang/ts").BinaryExpression): Promise<Term> => {
    const op = n.operatorToken.getText()
    if (n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const target = await targetOf(n.left)
      if (target === undefined) {
        if (ts.isPropertyAccessExpression(n.left) || ts.isElementAccessExpression(n.left)) {
          const key = ts.isPropertyAccessExpression(n.left) ? atom(n.left.name.text) : await expression(n.left.argumentExpression)
          // A const created in setup is read from its binding on each invocation.
          // Replaying its initializer inside a watcher would duplicate side effects.
          const base = n.left.expression
          const init = bindings.framework === "vue" && (await localSlot(base)) === undefined && (await bindings.constant(base))
          const external =
            init && ts.isCallExpression(init) && (await host.read(base)) === undefined && (await host.shared(base)) === undefined ? await host.external(base) : undefined
          return { kind: "mutate", receiver: external === undefined ? await expression(base) : { kind: "slot", id: external }, op, args: [key, await expression(n.right)] }
        }
        return opaque(reason(n, "Write to unresolved storage"), [await expression(n.right)])
      }
      const prev: Term = { kind: target.signal ? "signal" : target.shared ? "shared" : "slot", id: target.id }
      const rhs = await expression(n.right)
      if (op === "=") return { kind: "assign", ...target, value: rhs }
      const binaryOp = op.slice(0, -1)
      if (!BINARY.has(binaryOp)) return opaque(reason(n, "Unknown compound assignment"))
      if (binaryOp === "&&") return { kind: "choose", test: prev, yes: { kind: "assign", ...target, value: rhs }, no: prev }
      if (binaryOp === "||") return { kind: "choose", test: prev, yes: prev, no: { kind: "assign", ...target, value: rhs } }
      if (binaryOp === "??") {
        return { kind: "choose", test: { kind: "binary", op: "==", left: prev, right: atom(null) }, yes: { kind: "assign", ...target, value: rhs }, no: prev }
      }
      return { kind: "assign", ...target, value: { kind: "binary", op: binaryOp as Binary, left: prev, right: rhs } }
    }
    return BINARY.has(op) ? { kind: "binary", op: op as Binary, left: await expression(n.left), right: await expression(n.right) } : opaque(reason(n, `Unknown operator ${op}`))
  }

  const lowerCall = async (call: Call): Promise<Term> => {
    const unresolved = async (what: string) => {
      const callee = unwrapExpr(ts, call.expression)
      const result: Term = { kind: "opaque", reason: reason(call, what), args: await mapAsync(call.arguments, expression), isCall: true }
      if (bindings.framework === "svelte" && ts.isPropertyAccessExpression(callee)) receivers.set(result, await expression(callee.expression))
      return result
    }
    if (call.questionDotToken !== undefined) return bindings.framework === "svelte" ? await unresolved("Optional call") : opaque(reason(call, "Optional call"))
    const get = await host.read(call)
    if (get) return { kind: get.kind, id: get.id }
    const set = await host.signalCall(call)
    if (set) {
      let value: Term
      const fn = await bindings.callback(call.arguments[0])
      if (fn !== undefined && set.fnArg) value = { kind: "call", fn: await lowerFunction(fn), args: [{ kind: "untrack", value: { kind: "signal", id: set.id } }] }
      else if (fn !== undefined || (set.fnArg && call.arguments[0] === undefined)) value = opaque(reason(call, "Unsupported signal updater"))
      else value = call.arguments[0] !== undefined ? await expression(call.arguments[0]) : atom(undefined)
      if (call.arguments.length > 1) return opaque(reason(call, "Extra signal write arguments"), await mapAsync(call.arguments, expression))
      return { kind: "assign", id: set.id, signal: true, value }
    }
    const e = unwrapExpr(ts, call.expression)
    const local = await localSlot(e)
    if (local !== undefined && (await bindings.callback(e)) === undefined)
      return { kind: "invoke", target: { kind: "slot", id: local }, args: await mapAsync(call.arguments, expression) }
    const api = await bindings.api(e)
    if (api !== undefined && UNTRACK.has(api) && api !== "pauseTracking") {
      const fn = await bindings.callback(call.arguments[0])
      if (fn !== undefined && call.arguments.length === 1) return { kind: "untrack", value: { kind: "call", fn: await lowerFunction(fn), args: [] } }
    }
    if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression)) {
      const base = e.expression.text
      if ((await bindings.builtin(e.expression, base)) && INTRINSICS.get(base)?.has(e.name.text)) {
        return { kind: "intrinsic", name: `${base}.${e.name.text}` as Extract<Term, { kind: "intrinsic" }>["name"], args: await mapAsync(call.arguments, expression) }
      }
    }
    if (ts.isIdentifier(e) && (e.text === "Boolean" || e.text === "Number" || e.text === "String" || e.text === "encodeURIComponent") && (await bindings.builtin(e, e.text))) {
      return { kind: "intrinsic", name: e.text, args: await mapAsync(call.arguments, expression) }
    }
    if (ts.isPropertyAccessExpression(e) && ARRAY_MUTATORS.has(e.name.text)) {
      const arg = call.arguments[0]
      if (e.name.text === "push" && call.arguments.length === 1 && arg !== undefined && ts.isSpreadElement(arg))
        return { kind: "mutate", receiver: await expression(e.expression), op: "push-spread", args: [await expression(arg.expression)] }
      return { kind: "mutate", receiver: await expression(e.expression), op: e.name.text, args: await mapAsync(call.arguments, expression) }
    }
    if (ts.isPropertyAccessExpression(e) && (e.name.text === "map" || e.name.text === "reduce")) {
      const lowerIterArg = async (arg: TsExpression, index: number): Promise<Term> => {
        const u = unwrapExpr(ts, arg)
        if (index === 0 && ts.isIdentifier(u) && PURE_CALLBACK_BUILTINS.has(u.text) && (await bindings.builtin(u, u.text))) {
          const p = `__builtin_arg@${u.pos}`
          return {
            kind: "closure",
            fn: {
              params: [p],
              body: [{ kind: "return", value: { kind: "intrinsic", name: u.text as Extract<Term, { kind: "intrinsic" }>["name"], args: [{ kind: "slot", id: p }] } }],
            },
          }
        }
        return await expression(arg)
      }
      const receiver = await expression(e.expression)
      const iterArgs = await mapAsync(call.arguments, lowerIterArg)
      return { kind: "operation", operation: e.name.text === "map" ? "array-map" : "array-reduce", name: e.name.text, args: [receiver, ...iterArgs] }
    }
    const operation = await reactiveOperationOf(bindings, call)
    if (operation !== undefined) return { kind: "operation", operation: operation.operation, name: operation.name, args: await mapAsync(operation.args, expression) }
    const fn = await bindings.callback(e)
    if (fn !== undefined && !ts.isMethodDeclaration(fn)) {
      const lowered = await lowerFunction(fn)
      const callTerm: Term = { kind: "call", fn: lowered, args: await mapAsync(call.arguments, expression) }
      return lowered.async && !ts.isAwaitExpression(call.parent)
        ? { kind: "operation", operation: "defer", name: "async call", args: [{ kind: "closure", fn: lowered }, ...callTerm.args] }
        : callTerm
    }
    if (ts.isPropertyAccessExpression(e) && (await bindings.builtin(e.expression, "console")) && (e.name.text === "log" || e.name.text === "debug" || e.name.text === "error")) {
      return await reduceAsync(call.arguments, async (prev, arg) => ({ kind: "binary", op: ",", left: prev, right: await expression(arg) }), atom(undefined))
    }
    if (bindings.framework === "vue" && ts.isIdentifier(e) && ts.isAwaitExpression(call.parent)) {
      const decl = await bindings.declaration(e)
      if (decl && ts.isImportSpecifier(decl) && !decl.isTypeOnly && !isTypeOnlyImport(decl.parent.parent)) {
        const mod = decl.parent.parent.parent.moduleSpecifier
        if (ts.isStringLiteral(mod))
          return {
            kind: "operation",
            operation: "external-await",
            name: `${mod.text}#${decl.propertyName?.text ?? decl.name.text}`,
            args: await mapAsync(call.arguments, expression),
          }
      }
    }
    return await unresolved("Call with unknown reactive behavior")
  }

  const lowerRecord = async (expr: import("../lang/ts").ObjectLiteralExpression | import("../lang/ts").ArrayLiteralExpression): Promise<Term> => {
    if (ts.isArrayLiteralExpression(expr))
      return {
        kind: "record",
        array: true,
        fields: await mapAsync(expr.elements, async (n, i) => ({
          key: String(i),
          value: ts.isSpreadElement(n) ? await expression(n.expression) : ts.isOmittedExpression(n) ? atom(undefined) : await expression(n),
          ...(ts.isSpreadElement(n) ? { spread: true } : {}),
          ...(ts.isOmittedExpression(n) ? { hole: true } : {}),
        })),
      }
    const fields: Extract<Term, { kind: "record" }>["fields"][number][] = []
    for (const p of expr.properties) {
      if (ts.isSpreadAssignment(p)) fields.push({ key: "", value: await expression(p.expression), spread: true })
      else if (ts.isShorthandPropertyAssignment(p)) {
        // The identifier on a shorthand is the property symbol. Resolve the
        // value symbol separately so {id} and {id: id} read the same binding.
        const symbol = await bindings.program.checker.getShorthandAssignmentValueSymbol(p)
        const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
        const binding = decl && (ts.isVariableDeclaration(decl) || ts.isParameter(decl) || ts.isBindingElement(decl) || ts.isImportSpecifier(decl)) ? decl.name : undefined
        fields.push({ key: p.name.text, value: binding && ts.isIdentifier(binding) ? await expression(binding) : await expression(p.name) })
      } else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) || ts.isNumericLiteral(p.name)) && p.name.text !== "__proto__") {
        fields.push({ key: p.name.text, value: await expression(p.initializer) })
      } else return opaque(reason(p, "Unsupported object property"))
    }
    return { kind: "record", array: false, fields }
  }

  const expression = async (node: TsExpression): Promise<Term> => {
    const result = await lowerExpression(node)
    if (bindings.framework === "svelte" && !origins.has(result)) origins.set(result, unwrapExpr(ts, node))
    return result
  }
  const lowerExpression = async (node: TsExpression): Promise<Term> => {
    const n = unwrapExpr(ts, node)
    if (active.has(n)) return opaque(reason(n, "Circular value initializer"))
    if (ts.isNumericLiteral(n)) return atom(Number(n.text))
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return atom(n.text)
    if (ts.isTemplateExpression(n)) {
      let prefix = atom(n.head.text)
      for (const span of n.templateSpans) {
        prefix = { kind: "binary", op: "+", left: { kind: "binary", op: "+", left: prefix, right: await expression(span.expression) }, right: atom(span.literal.text) }
      }
      return prefix
    }
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return atom(n.kind === ts.SyntaxKind.TrueKeyword)
    if (n.kind === ts.SyntaxKind.NullKeyword) return atom(null)
    if (ts.isIdentifier(n)) {
      if ((n.text === "window" || n.text === "document") && (await bindings.builtin(n, n.text))) return { kind: "operation", operation: "target", name: n.text, args: [] }
      if (await bindings.builtin(n, "undefined")) return atom(undefined)
      if (await bindings.builtin(n, "NaN")) return atom(NaN)
      if (await bindings.builtin(n, "Infinity")) return atom(Infinity)
    }
    if (ts.isCallExpression(n)) return await lowerCall(n)
    if (ts.isNewExpression(n)) {
      const op = await reactiveNewOperationOf(bindings, n)
      if (op !== undefined) return { kind: "operation", operation: op.operation, name: op.name, args: await mapAsync(op.args, expression) }
    }
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return { kind: "closure", fn: await lowerFunction(n) }
    // A callback-local snapshot keeps the value captured before an await.
    const local = await localSlot(n)
    if (local !== undefined) return { kind: "slot", id: local }
    const source = await host.read(n)
    if (source !== undefined) return { kind: source.kind, id: source.id }
    const shared = await host.shared(n)
    if (shared !== undefined) return { kind: "shared", id: shared }
    if (ts.isBinaryExpression(n)) return await lowerBinary(n)
    if (ts.isConditionalExpression(n)) return { kind: "choose", test: await expression(n.condition), yes: await expression(n.whenTrue), no: await expression(n.whenFalse) }
    if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) {
      const inc = n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken
      if (!inc) return { kind: "unary", op: ts.tokenToString(n.operator) as Unary, value: await expression(n.operand) }
      const target = await targetOf(n.operand)
      return target === undefined
        ? opaque(reason(n, "Increment of unresolved storage"))
        : { kind: "increment", ...target, delta: n.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1, prefix: ts.isPrefixUnaryExpression(n) }
    }
    if (ts.isVoidExpression(n) || ts.isTypeOfExpression(n)) return { kind: "unary", op: ts.isVoidExpression(n) ? "void" : "typeof", value: await expression(n.expression) }
    if (ts.isAwaitExpression(n)) return { kind: "await", value: await expression(n.expression) }
    if (ts.isObjectLiteralExpression(n) || ts.isArrayLiteralExpression(n)) return await lowerRecord(n)
    const init = await bindings.constant(n)
    if (init !== undefined && !ts.isObjectLiteralExpression(unwrapExpr(ts, init)) && !ts.isArrayLiteralExpression(unwrapExpr(ts, init))) {
      active.add(n)
      const t = await expression(init)
      active.delete(n)
      return t
    }
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
      if (n.questionDotToken !== undefined) {
        const key = ts.isElementAccessExpression(n) ? await expression(n.argumentExpression) : atom(n.name.text)
        return { kind: "property", optional: true, object: await expression(n.expression), key }
      }
      if (
        ts.isPropertyAccessExpression(n) &&
        n.name.text === "prototype" &&
        ((await bindings.builtin(n.expression, "Object")) || (await bindings.builtin(n.expression, "Array")))
      ) {
        return { kind: "operation", operation: "prototype", name: (unwrapExpr(ts, n.expression) as import("../lang/ts").Identifier).text, args: [] }
      }
      if (ts.isPropertyAccessExpression(n) && (await bindings.builtin(n.expression, "Number"))) {
        switch (n.name.text) {
          case "MAX_SAFE_INTEGER":
            return atom(Number.MAX_SAFE_INTEGER)
          case "MIN_SAFE_INTEGER":
            return atom(Number.MIN_SAFE_INTEGER)
          case "MAX_VALUE":
            return atom(Number.MAX_VALUE)
          case "MIN_VALUE":
            return atom(Number.MIN_VALUE)
          case "EPSILON":
            return atom(Number.EPSILON)
          case "POSITIVE_INFINITY":
            return atom(Infinity)
          case "NEGATIVE_INFINITY":
            return atom(-Infinity)
          case "NaN":
            return atom(NaN)
        }
      }
      const key = ts.isPropertyAccessExpression(n) ? atom(n.name.text) : await expression(n.argumentExpression)
      const base = await bindings.constant(n.expression)
      if (base && ts.isObjectLiteralExpression(base)) {
        const p = base.properties.find((property) => ts.isPropertyAssignment(property) && property.name.getText() === (ts.isPropertyAccessExpression(n) ? n.name.text : ""))
        if (p && ts.isPropertyAssignment(p)) return await expression(p.initializer)
      }
      // A property of a signal value must still execute the getter. Treating
      // items.length as one external slot would erase the read of items.
      let root = unwrapExpr(ts, n.expression)
      while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) {
        if ((await host.read(root)) !== undefined || (await host.shared(root)) !== undefined) break
        root = unwrapExpr(ts, root.expression)
      }
      const external =
        (await localSlot(root)) !== undefined || (await host.shared(root)) !== undefined || (await host.read(root)) !== undefined ? undefined : await host.external(n)
      return external !== undefined ? { kind: "slot", id: external } : { kind: "property", object: await expression(n.expression), key }
    }
    const external = await host.external(n)
    return external !== undefined ? { kind: "slot", id: external } : opaque(reason(n, `Cannot lower ${ts.SyntaxKind[n.kind]}`))
  }
  return { expression, statement, lowerFunction, origins, receivers }
}
