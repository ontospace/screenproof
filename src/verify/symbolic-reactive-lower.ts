import { unwrapExpr, type TsExpression, type TsNode } from "./ast-utils"
import { reactiveOperationOf, reactiveNewOperationOf, reactiveParameterContract } from "./symbolic-reactive-operations"
import type { ReactiveBindings } from "./symbolic-reactive-bindings"
import { atom, opaque, type Binary, type ReactiveFunction, type ReactiveStatement, type Term, type Unary } from "./symbolic-reactive-program"

type Fn = import("typescript").FunctionLikeDeclaration
type Call = import("typescript").CallExpression
type Statement = import("typescript").Statement

interface LoweringHost {
  readonly bindings: ReactiveBindings
  readonly read: (expr: TsExpression) => { readonly id: string; readonly kind: "signal" | "derive" } | undefined
  readonly write: (expr: TsExpression) => string | undefined
  readonly signalCall: (call: Call) => { readonly id: string; readonly fnArg: boolean } | undefined
  readonly shared: (expr: TsExpression) => string | undefined
  readonly external: (expr: TsExpression) => string | undefined
}

const BINARY = new Set<string>(["+", "-", "*", "/", "%", "**", "<", "<=", ">", ">=", "===", "!==", "==", "!=", "&&", "||", "??", "&", "|", "^", "<<", ">>", ">>>", ","])
const INTRINSICS = new Map<string, ReadonlySet<string>>([
  ["Object", new Set(["is"])],
  ["Number", new Set(["isNaN", "isFinite"])],
  ["Math", new Set(["abs", "min", "max", "round"])],
])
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
  const keyOf = (n: TsNode) => bindings.key(n)
  const localSlot = (expr: TsExpression): string | undefined => {
    if (!ts.isIdentifier(expr)) return undefined
    const decl = bindings.declaration(expr)
    if (!decl || (!ts.isVariableDeclaration(decl) && !ts.isParameter(decl) && !ts.isBindingElement(decl))) return undefined
    for (let parent: TsNode | undefined = decl.parent; parent; parent = parent.parent) if (active.has(parent)) return keyOf(expr)
    return undefined
  }

  const lowerFunction = (fn: Fn): ReactiveFunction => {
    if (fn.body === undefined || active.has(fn) || active.size >= 12) {
      return { params: [], body: [{ kind: "expr", value: opaque(reason(fn, "Unknown or recursive callback")) }] }
    }
    active.add(fn)
    const params: string[] = []
    const paramTypes: NonNullable<ReactiveFunction["paramTypes"]>[number][] = []
    const parameterSetup: ReactiveStatement[] = []
    for (const param of fn.parameters) {
      const id = keyOf(param.name) ?? `param@${param.pos}`
      params.push(id)
      const type = bindings.program.checker.getTypeAtLocation(param.name)
      paramTypes.push(
        reactiveParameterContract(bindings, param) ??
          ((type.flags & ts.TypeFlags.NumberLike) !== 0 ? "number" : (type.flags & ts.TypeFlags.BooleanLike) !== 0 ? "boolean" : "unknown")
      )
      if (param.dotDotDotToken !== undefined || param.initializer !== undefined) {
        parameterSetup.push({ kind: "expr", value: opaque(reason(param, "Rest or default callback parameter")) })
      }
      if (!ts.isIdentifier(param.name)) parameterSetup.push(...bindLocal(param.name, { kind: "slot", id }))
      else if (bindings.framework === "angular" && ts.isParameterPropertyDeclaration(param, fn)) {
        // TS parameter properties initialize the instance slot from the argument.
        // The two bindings can subsequently be assigned independently.
        parameterSetup.push({ kind: "expr", value: { kind: "assign", signal: false, shared: true, id, value: { kind: "slot", id } } })
      }
    }
    const body: readonly ReactiveStatement[] = ts.isBlock(fn.body) ? lowerStatements(fn.body.statements) : [{ kind: "return", value: expression(fn.body) }]
    active.delete(fn)
    return { params, paramTypes, async: fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false, body: [...parameterSetup, ...body] }
  }

  const bindLocal = (binding: import("typescript").BindingName, value: Term): ReactiveStatement[] => {
    if (ts.isIdentifier(binding)) return [{ kind: "local", id: keyOf(binding) ?? `local@${binding.pos}`, value }]
    const id = `pattern@${binding.pos}`
    const setup: ReactiveStatement[] = [{ kind: "local", id, value }]
    binding.elements.forEach((element, index) => {
      if (ts.isOmittedExpression(element)) return
      if (element.dotDotDotToken || element.initializer || (element.propertyName && ts.isComputedPropertyName(element.propertyName))) {
        setup.push({ kind: "expr", value: opaque(reason(element, "Computed, rest, or default destructured binding")) })
        return
      }
      const member = element.propertyName?.getText() ?? (ts.isArrayBindingPattern(binding) ? String(index) : ts.isIdentifier(element.name) ? element.name.text : "")
      setup.push(...bindLocal(element.name, { kind: "property", object: { kind: "slot", id }, key: atom(member) }))
    })
    return setup
  }

  const lowerStatements = (statements: readonly Statement[]): ReactiveStatement[] => statements.flatMap(statement)
  const statement = (node: Statement): readonly ReactiveStatement[] => {
    if (ts.isBlock(node)) return lowerStatements(node.statements)
    if (ts.isBreakStatement(node) && !node.label) return [{ kind: "break" }]
    if (ts.isExpressionStatement(node)) return [{ kind: "expr", value: expression(node.expression) }]
    if (ts.isReturnStatement(node) || ts.isThrowStatement(node))
      return [{ kind: ts.isReturnStatement(node) ? "return" : "throw", value: node.expression ? expression(node.expression) : atom(undefined) }]
    if (ts.isVariableStatement(node)) return node.declarationList.declarations.flatMap((d) => bindLocal(d.name, d.initializer ? expression(d.initializer) : atom(undefined)))
    if (ts.isIfStatement(node))
      return [{ kind: "if", test: expression(node.expression), yes: statement(node.thenStatement), no: node.elseStatement ? statement(node.elseStatement) : [] }]
    if (ts.isWhileStatement(node)) return [{ kind: "loop", test: expression(node.expression), body: statement(node.statement), after: [] }]
    if (ts.isForStatement(node)) {
      const init =
        node.initializer === undefined
          ? []
          : ts.isVariableDeclarationList(node.initializer)
            ? node.initializer.declarations.flatMap((d) => bindLocal(d.name, d.initializer ? expression(d.initializer) : atom(undefined)))
            : [{ kind: "expr" as const, value: expression(node.initializer) }]
      return [
        ...init,
        {
          kind: "loop",
          test: node.condition === undefined ? atom(true) : expression(node.condition),
          body: statement(node.statement),
          after: node.incrementor === undefined ? [] : [{ kind: "expr", value: expression(node.incrementor) }],
        },
      ]
    }
    if (ts.isTryStatement(node)) {
      const catcher = node.catchClause
      const binding = catcher?.variableDeclaration
      if (binding !== undefined && !ts.isIdentifier(binding.name)) return [{ kind: "expr", value: opaque(reason(node, "Destructured catch binding")) }]
      const catchId = binding !== undefined ? keyOf(binding.name) : undefined
      return [
        {
          kind: "try",
          body: lowerStatements(node.tryBlock.statements),
          ...(catcher !== undefined ? { catchBody: lowerStatements(catcher.block.statements) } : {}),
          ...(catchId !== undefined ? { catchId } : {}),
          ...(node.finallyBlock !== undefined ? { finallyBody: lowerStatements(node.finallyBlock.statements) } : {}),
        },
      ]
    }
    if (ts.isFunctionDeclaration(node) || ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node) || ts.isEmptyStatement(node)) return []
    return [{ kind: "expr", value: opaque(reason(node, `Unsupported ${ts.SyntaxKind[node.kind]}`)) }]
  }

  const targetOf = (left: TsExpression): { id: string; signal: boolean; shared?: boolean } | undefined => {
    const id = host.write(left)
    if (id !== undefined) return { id, signal: true }
    const local = localSlot(left)
    if (local !== undefined) return { id: local, signal: false }
    const shared = host.shared(left)
    return shared !== undefined ? { id: shared, signal: false, shared: true } : undefined
  }

  const lowerBinary = (n: import("typescript").BinaryExpression): Term => {
    const op = n.operatorToken.getText()
    if (n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const target = targetOf(n.left)
      if (target === undefined) {
        if (ts.isPropertyAccessExpression(n.left) || ts.isElementAccessExpression(n.left)) {
          const key = ts.isPropertyAccessExpression(n.left) ? atom(n.left.name.text) : expression(n.left.argumentExpression)
          // A const created in setup is read from its binding on each invocation.
          // Replaying its initializer inside a watcher would duplicate side effects.
          const base = n.left.expression
          const init = bindings.framework === "vue" && localSlot(base) === undefined && bindings.constant(base)
          const external = init && ts.isCallExpression(init) && host.read(base) === undefined && host.shared(base) === undefined ? host.external(base) : undefined
          return { kind: "mutate", receiver: external === undefined ? expression(base) : { kind: "slot", id: external }, op, args: [key, expression(n.right)] }
        }
        return opaque(reason(n, "Write to unresolved storage"), [expression(n.right)])
      }
      const prev: Term = { kind: target.signal ? "signal" : target.shared ? "shared" : "slot", id: target.id }
      const rhs = expression(n.right)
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
    return BINARY.has(op) ? { kind: "binary", op: op as Binary, left: expression(n.left), right: expression(n.right) } : opaque(reason(n, `Unknown operator ${op}`))
  }

  const lowerCall = (call: Call): Term => {
    const unresolved = (what: string) => {
      const callee = unwrapExpr(ts, call.expression)
      const result = opaque(reason(call, what), call.arguments.map(expression))
      if (bindings.framework === "svelte" && ts.isPropertyAccessExpression(callee)) receivers.set(result, expression(callee.expression))
      return result
    }
    if (call.questionDotToken !== undefined) return bindings.framework === "svelte" ? unresolved("Optional call") : opaque(reason(call, "Optional call"))
    const get = host.read(call)
    if (get) return { kind: get.kind, id: get.id }
    const set = host.signalCall(call)
    if (set) {
      let value: Term
      const fn = bindings.callback(call.arguments[0])
      if (fn !== undefined && set.fnArg) value = { kind: "call", fn: lowerFunction(fn), args: [{ kind: "untrack", value: { kind: "signal", id: set.id } }] }
      else if (fn !== undefined || (set.fnArg && call.arguments[0] === undefined)) value = opaque(reason(call, "Unsupported signal updater"))
      else value = call.arguments[0] !== undefined ? expression(call.arguments[0]) : atom(undefined)
      if (call.arguments.length > 1) return opaque(reason(call, "Extra signal write arguments"), call.arguments.map(expression))
      return { kind: "assign", id: set.id, signal: true, value }
    }
    const e = unwrapExpr(ts, call.expression)
    const local = localSlot(e)
    if (local !== undefined && bindings.callback(e) === undefined) return { kind: "invoke", target: { kind: "slot", id: local }, args: call.arguments.map(expression) }
    const api = bindings.api(e)
    if (api !== undefined && UNTRACK.has(api) && api !== "pauseTracking") {
      const fn = bindings.callback(call.arguments[0])
      if (fn !== undefined && call.arguments.length === 1) return { kind: "untrack", value: { kind: "call", fn: lowerFunction(fn), args: [] } }
    }
    if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression)) {
      const base = e.expression.text
      if (bindings.builtin(e.expression, base) && INTRINSICS.get(base)?.has(e.name.text)) {
        return { kind: "intrinsic", name: `${base}.${e.name.text}` as Extract<Term, { kind: "intrinsic" }>["name"], args: call.arguments.map(expression) }
      }
    }
    if (ts.isIdentifier(e) && (e.text === "Boolean" || e.text === "Number" || e.text === "String" || e.text === "encodeURIComponent") && bindings.builtin(e, e.text)) {
      return { kind: "intrinsic", name: e.text, args: call.arguments.map(expression) }
    }
    if (ts.isPropertyAccessExpression(e) && ARRAY_MUTATORS.has(e.name.text)) {
      const arg = call.arguments[0]
      if (e.name.text === "push" && call.arguments.length === 1 && arg !== undefined && ts.isSpreadElement(arg))
        return { kind: "mutate", receiver: expression(e.expression), op: "push-spread", args: [expression(arg.expression)] }
      return { kind: "mutate", receiver: expression(e.expression), op: e.name.text, args: call.arguments.map(expression) }
    }
    const operation = reactiveOperationOf(bindings, call)
    if (operation !== undefined) return { kind: "operation", operation: operation.operation, name: operation.name, args: operation.args.map(expression) }
    const fn = bindings.callback(e)
    if (fn !== undefined && !ts.isMethodDeclaration(fn)) {
      const lowered = lowerFunction(fn)
      const callTerm: Term = { kind: "call", fn: lowered, args: call.arguments.map(expression) }
      return lowered.async && !ts.isAwaitExpression(call.parent)
        ? { kind: "operation", operation: "defer", name: "async call", args: [{ kind: "closure", fn: lowered }, ...callTerm.args] }
        : callTerm
    }
    if (ts.isPropertyAccessExpression(e) && bindings.builtin(e.expression, "console") && (e.name.text === "log" || e.name.text === "debug" || e.name.text === "error")) {
      return call.arguments.reduce<Term>((prev, arg) => ({ kind: "binary", op: ",", left: prev, right: expression(arg) }), atom(undefined))
    }
    if (bindings.framework === "vue" && ts.isIdentifier(e) && ts.isAwaitExpression(call.parent)) {
      const decl = bindings.declaration(e)
      if (decl && ts.isImportSpecifier(decl) && !decl.isTypeOnly && !decl.parent.parent.isTypeOnly) {
        const mod = decl.parent.parent.parent.moduleSpecifier
        if (ts.isStringLiteral(mod))
          return { kind: "operation", operation: "external-await", name: `${mod.text}#${decl.propertyName?.text ?? decl.name.text}`, args: call.arguments.map(expression) }
      }
    }
    return unresolved("Call with unknown reactive behavior")
  }

  const lowerRecord = (expr: import("typescript").ObjectLiteralExpression | import("typescript").ArrayLiteralExpression): Term => {
    if (ts.isArrayLiteralExpression(expr))
      return {
        kind: "record",
        array: true,
        fields: expr.elements.map((n, i) => ({
          key: String(i),
          value: ts.isSpreadElement(n) ? expression(n.expression) : ts.isOmittedExpression(n) ? atom(undefined) : expression(n),
          ...(ts.isSpreadElement(n) ? { spread: true } : {}),
        })),
      }
    const fields: Extract<Term, { kind: "record" }>["fields"][number][] = []
    for (const p of expr.properties) {
      if (ts.isSpreadAssignment(p)) fields.push({ key: "", value: expression(p.expression), spread: true })
      else if (ts.isShorthandPropertyAssignment(p)) {
        // The identifier on a shorthand is the property symbol. Resolve the
        // value symbol separately so {id} and {id: id} read the same binding.
        const symbol = bindings.program.checker.getShorthandAssignmentValueSymbol(p)
        const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
        const binding = decl && (ts.isVariableDeclaration(decl) || ts.isParameter(decl) || ts.isBindingElement(decl) || ts.isImportSpecifier(decl)) ? decl.name : undefined
        fields.push({ key: p.name.text, value: binding && ts.isIdentifier(binding) ? expression(binding) : expression(p.name) })
      } else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) || ts.isNumericLiteral(p.name)) && p.name.text !== "__proto__") {
        fields.push({ key: p.name.text, value: expression(p.initializer) })
      } else return opaque(reason(p, "Unsupported object property"))
    }
    return { kind: "record", array: false, fields }
  }

  const expression = (node: TsExpression): Term => {
    const result = lowerExpression(node)
    if (bindings.framework === "svelte" && !origins.has(result)) origins.set(result, unwrapExpr(ts, node))
    return result
  }
  const lowerExpression = (node: TsExpression): Term => {
    const n = unwrapExpr(ts, node)
    if (active.has(n)) return opaque(reason(n, "Circular value initializer"))
    if (ts.isNumericLiteral(n)) return atom(Number(n.text))
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return atom(n.text)
    if (ts.isTemplateExpression(n)) {
      let prefix = atom(n.head.text)
      for (const span of n.templateSpans) {
        prefix = { kind: "binary", op: "+", left: { kind: "binary", op: "+", left: prefix, right: expression(span.expression) }, right: atom(span.literal.text) }
      }
      return prefix
    }
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword) return atom(n.kind === ts.SyntaxKind.TrueKeyword)
    if (n.kind === ts.SyntaxKind.NullKeyword) return atom(null)
    if (ts.isIdentifier(n)) {
      if ((n.text === "window" || n.text === "document") && bindings.builtin(n, n.text)) return { kind: "operation", operation: "target", name: n.text, args: [] }
      if (bindings.builtin(n, "undefined")) return atom(undefined)
      if (bindings.builtin(n, "NaN")) return atom(NaN)
      if (bindings.builtin(n, "Infinity")) return atom(Infinity)
    }
    if (ts.isCallExpression(n)) return lowerCall(n)
    if (ts.isNewExpression(n)) {
      const op = reactiveNewOperationOf(bindings, n)
      if (op !== undefined) return { kind: "operation", operation: op.operation, name: op.name, args: op.args.map(expression) }
    }
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return { kind: "closure", fn: lowerFunction(n) }
    // A callback-local snapshot keeps the value captured before an await.
    const local = localSlot(n)
    if (local !== undefined) return { kind: "slot", id: local }
    const source = host.read(n)
    if (source !== undefined) return { kind: source.kind, id: source.id }
    const shared = host.shared(n)
    if (shared !== undefined) return { kind: "shared", id: shared }
    if (ts.isBinaryExpression(n)) return lowerBinary(n)
    if (ts.isConditionalExpression(n)) return { kind: "choose", test: expression(n.condition), yes: expression(n.whenTrue), no: expression(n.whenFalse) }
    if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) {
      const inc = n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken
      if (!inc) return { kind: "unary", op: ts.tokenToString(n.operator) as Unary, value: expression(n.operand) }
      const target = targetOf(n.operand)
      return target === undefined
        ? opaque(reason(n, "Increment of unresolved storage"))
        : { kind: "increment", ...target, delta: n.operator === ts.SyntaxKind.PlusPlusToken ? 1 : -1, prefix: ts.isPrefixUnaryExpression(n) }
    }
    if (ts.isVoidExpression(n) || ts.isTypeOfExpression(n)) return { kind: "unary", op: ts.isVoidExpression(n) ? "void" : "typeof", value: expression(n.expression) }
    if (ts.isAwaitExpression(n)) return { kind: "await", value: expression(n.expression) }
    if (ts.isObjectLiteralExpression(n) || ts.isArrayLiteralExpression(n)) return lowerRecord(n)
    const init = bindings.constant(n)
    if (init !== undefined && !ts.isObjectLiteralExpression(unwrapExpr(ts, init)) && !ts.isArrayLiteralExpression(unwrapExpr(ts, init))) {
      active.add(n)
      const t = expression(init)
      active.delete(n)
      return t
    }
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
      if (n.questionDotToken !== undefined) {
        if (ts.isElementAccessExpression(n)) return opaque(reason(n, "Optional computed property access"))
        return { kind: "property", optional: true, object: expression(n.expression), key: atom(n.name.text) }
      }
      if (ts.isPropertyAccessExpression(n) && bindings.builtin(n.expression, "Number")) {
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
      const key = ts.isPropertyAccessExpression(n) ? atom(n.name.text) : expression(n.argumentExpression)
      const base = bindings.constant(n.expression)
      if (base && ts.isObjectLiteralExpression(base)) {
        const p = base.properties.find((property) => ts.isPropertyAssignment(property) && property.name.getText() === (ts.isPropertyAccessExpression(n) ? n.name.text : ""))
        if (p && ts.isPropertyAssignment(p)) return expression(p.initializer)
      }
      // A property of a signal value must still execute the getter. Treating
      // items.length as one external slot would erase the read of items.
      let root = unwrapExpr(ts, n.expression)
      while (ts.isPropertyAccessExpression(root) || ts.isElementAccessExpression(root)) {
        if (host.read(root) !== undefined || host.shared(root) !== undefined) break
        root = unwrapExpr(ts, root.expression)
      }
      const external = localSlot(root) !== undefined || host.shared(root) !== undefined || host.read(root) !== undefined ? undefined : host.external(n)
      return external !== undefined ? { kind: "slot", id: external } : { kind: "property", object: expression(n.expression), key }
    }
    const external = host.external(n)
    return external !== undefined ? { kind: "slot", id: external } : opaque(reason(n, `Cannot lower ${ts.SyntaxKind[n.kind]}`))
  }
  return { expression, statement, lowerFunction, origins, receivers }
}
