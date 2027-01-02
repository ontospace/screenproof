import { mapAsync } from "../../lang/ts/async"
import type { BindingName, CallExpression, Expression, Identifier, Statement, Symbol, TryStatement, Type } from "../../lang/ts"
import type { DataflowProgram } from "../ts-dataflow"
import { Fault, scalar, Unsupported } from "./domain"
import { intrinsic, type Entry } from "./entries"
import { Heap, native, nullish, ref, typeOf, undefinedValue, unskip, type Local, type Value } from "./values"

export type Hosts = { stringSources: readonly string[]; stringPrinters: readonly string[] }
class Return {
  constructor(readonly value: Value) {}
}
export class Execution extends Heap {
  readonly assumptions = new Set<string>()
  readonly conditional = new Set<string>()
  readonly gaps = new Set<string>()
  entered = false
  private readonly frames = [new Map<Symbol, Value>()]
  private readonly active = new Set<Local>()
  private calls = 0
  private steps = 0
  private readonly ts
  constructor(
    private readonly program: DataflowProgram,
    private readonly hosts: Hosts,
    prefix: readonly number[]
  ) {
    super(prefix)
    this.ts = program.ts
  }

  private async input(name: string, type: Type): Promise<Value> {
    const { TypeFlags: f } = this.ts
    if (type.isUnion()) {
      const which = Number(
        this.choose(
          name + " alternative",
          type.types.map((_, i) => String(i))
        )
      )
      return await this.input(name, type.types[which]!)
    }
    if (type.flags & f.String) return this.text(name)
    if (type.isStringLiteral()) return this.fixed(name, type.value)
    if (type.flags & f.BooleanLiteral) return this.fixed(name, (await this.program.checker.typeToString(type)) === "true")
    if (type.flags & f.Boolean) return this.fixed(name, this.choose(name, ["false", "true"]) === "true")
    if (type.flags & f.Undefined) return this.fixed(name, undefined)
    if (type.flags & f.Null) return this.fixed(name, null)
    const signatures = await type.getCallSignatures()
    if (signatures.length) return { kind: "external", name, stringResult: signatures.length === 1 && !!((await signatures[0]!.getReturnType()).flags & f.String) }
    if (type.flags & (f.Any | f.Unknown)) {
      this.gaps.add("Only the string subset of " + name + " was explored.")
      return this.text(name)
    }
    throw new Unsupported("Unsupported entry domain for " + name + ".")
  }

  async run(entry: Entry) {
    const file = entry.site.getSourceFile()
    this.entered = !entry.fn
    await this.statements(file.statements)
    if (entry.fn) {
      // The module has its own root. Its setup can seed the heap, but
      // cannot discharge a dead obligation in an exported function.
      this.parses = this.conversions = this.projections = 0
      this.entered = true
      const args = await mapAsync(entry.fn.parameters, async (p) => await this.input(p.name.getText(), await this.program.checker.getTypeAtLocation(p)))
      await this.invoke(entry.fn, args)
    }
  }

  private async identifier(n: Identifier): Promise<Value> {
    const sym = await this.program.symbolOf(n)
    if (sym) {
      for (let i = this.frames.length - 1; i >= 0; i--) {
        const value = this.frames[i]!.get(sym)
        if (value) return value
      }
    }
    const { ts } = this
    if (await intrinsic(this.program, n)) {
      if (n.text === "undefined") return undefinedValue
      if (["String", "Boolean", "JSON", "Array", "Object", "console", "globalThis", "Error", "TypeError", "SyntaxError"].includes(n.text)) return native(n.text)
      if (!sym && ((ts.isCallExpression(n.parent) && n.parent.expression === n) || this.hosts.stringPrinters.includes(n.text) || this.hosts.stringSources.includes(n.text))) {
        this.assumptions.add(n.text + " is an available host function")
        return { kind: "external", name: n.text, stringResult: false }
      }
    }
    const body = sym?.declarations?.find((d) => ts.isFunctionDeclaration(d) && d.body)
    if (body && ts.isFunctionDeclaration(body)) {
      if (body.getSourceFile() !== n.getSourceFile()) throw new Unsupported("Imported function " + n.text + " requires a module model.")
      return { kind: "local", fn: body }
    }
    const decl = sym?.valueDeclaration
    if (decl && (ts.isFunctionDeclaration(decl) || (ts.isVariableDeclaration(decl) && ts.getCombinedModifierFlags(decl) & ts.ModifierFlags.Ambient))) {
      const signatures = await (await this.program.checker.getTypeAtLocation(n)).getCallSignatures()
      if (signatures.length > 0) {
        const stringResult = signatures.length === 1 && !!((await signatures[0]!.getReturnType()).flags & ts.TypeFlags.String)
        return { kind: "external", name: n.text, stringResult }
      }
      if ((await this.program.checker.getTypeAtLocation(n)).flags & ts.TypeFlags.String) {
        const input = this.text(n.text)
        this.frames[0]!.set(sym!, input)
        return input
      }
    }
    throw new Unsupported("Unresolved binding " + n.text + ".")
  }

  private async bind(name: BindingName, value: Value) {
    const { ts } = this
    if (ts.isIdentifier(name)) {
      const symbol = await this.program.symbolOf(name)
      if (!symbol) throw new Unsupported("Missing lexical binding.")
      this.frames.at(-1)!.set(symbol, value)
      return
    }
    if (!ts.isObjectBindingPattern(name)) throw new Unsupported("Iterator binding.")
    for (const item of name.elements) {
      const key = item.propertyName ?? item.name!
      if (item.dotDotDotToken || item.initializer || !(ts.isIdentifier(key) || ts.isStringLiteralLike(key))) throw new Unsupported("Computed, rest or default binding.")
      await this.bind(item.name!, this.read(value, key.text, item))
    }
  }

  private async invoke(fn: Local, args: readonly Value[]): Promise<Value> {
    if (!fn.body || fn.asteriskToken || this.ts.getCombinedModifierFlags(fn) & this.ts.ModifierFlags.Async) throw new Unsupported("Async, generator or missing function body.")
    if (this.active.has(fn) || this.active.size >= 32) throw new Unsupported("Recursive or deep call.")
    this.active.add(fn)
    this.frames.push(new Map())
    try {
      for (const [i, p] of fn.parameters.entries()) {
        if (p.dotDotDotToken || p.initializer) throw new Unsupported("Rest or default parameter.")
        await this.bind(p.name, args[i] ?? undefinedValue)
      }
      if (!this.ts.isBlock(fn.body)) return await this.value(fn.body)
      await this.statements(fn.body.statements)
      return undefinedValue
    } catch (e) {
      if (e instanceof Return) return e.value
      throw e
    } finally {
      this.frames.pop()
      this.active.delete(fn)
    }
  }

  private async call(callee: Value, args: Value[], site: CallExpression): Promise<Value> {
    const first = args[0] ?? undefinedValue
    if (callee.kind === "local") return await this.invoke(callee.fn, args)
    if (callee.kind === "external") {
      const { name } = callee
      if (this.hosts.stringPrinters.includes(name)) {
        this.assumptions.add(name + " applies String to its first argument and returns void")
        this.stringify(first, site)
        return undefinedValue
      }
      if (!args.length || callee.stringResult || this.hosts.stringSources.includes(name)) {
        if (callee.stringResult || this.hosts.stringSources.includes(name)) this.assumptions.add(name + "() supplies arbitrary text")
        else this.conditional.add(name + "() returns arbitrary text")
        return this.text(name + "()#" + ++this.calls)
      }
      // An ambient printer can ignore objects (e.g. window.print). Probe
      // conversion only as a conditional example, never as its semantics.
      if (first.kind === "ref" && first.json) {
        this.conditional.add(name + " converts its first argument with String")
        this.stringify(first, site)
      }
      throw new Unsupported("Unknown call " + name + ". Supply its implementation or a stringPrinters contract.")
    }
    if (callee.kind === "native") {
      switch (callee.name) {
        case "prototype.toString":
        case "prototype.join":
          if (callee.member === site.expression && callee.receiver && !args.length) return this.stringify(callee.receiver, site)
          break
        case "JSON.parse":
          if (args[1] && typeOf(args[1]) === "function") throw new Unsupported("JSON.parse reviver callbacks are not modeled.")
          return this.parseValue(first, site)
        case "String":
          return args.length ? this.stringify(first, site) : scalar("")
        case "Boolean":
          return scalar(this.truth(first))
        case "Array.isArray":
          return scalar(first.kind === "ref" && first.array)
        case "Object.hasOwn":
          if (first.kind === "ref" && args[1]) return scalar(this.has(first, this.key(args[1])))
          break
        case "console.log":
        case "console.warn":
        case "console.info":
        case "console.error":
          if (args.length <= 1) {
            this.assumptions.add("single-argument console output is a nonthrowing observer")
            return undefinedValue
          }
      }
    }
    if ((callee.kind === "ref" || callee.kind === "scalar") && callee.json) throw new Fault(site, "TypeError", "The selected JSON property is not callable.")
    throw new Unsupported("Unsupported invocation at " + site.getStart() + ".")
  }

  private async statements(nodes: readonly Statement[]) {
    for (const n of nodes) await this.statement(n)
  }

  private async attempt(n: TryStatement) {
    // Only runtime completions pass through catch/finally. Model splits
    // and unsupported operations must never be swallowed by user code.
    let pending: Fault | Return | undefined
    try {
      try {
        await this.statement(n.tryBlock)
      } catch (e) {
        if (!(e instanceof Fault) || !n.catchClause) throw e
        this.trace.push("caught " + e.exception)
        const binding = n.catchClause.variableDeclaration
        if (binding) await this.bind(binding.name, { kind: "caught", fault: e })
        await this.statement(n.catchClause.block)
      }
    } catch (e) {
      if (!(e instanceof Fault || e instanceof Return)) throw e
      pending = e
    }
    if (n.finallyBlock) await this.statement(n.finallyBlock)
    if (pending) throw pending
  }

  private async statement(n: Statement): Promise<void> {
    const { ts } = this
    if (ts.isBlock(n)) return await this.statements(n.statements)
    if (ts.isTryStatement(n)) return await this.attempt(n)
    if (ts.isReturnStatement(n)) throw new Return(n.expression ? await this.value(n.expression) : undefinedValue)
    if (ts.isThrowStatement(n)) {
      const arg = await this.value(n.expression)
      if (arg.kind === "caught") throw arg.fault
      throw new Unsupported("Explicit non-JSON throw.")
    }
    if (ts.isIfStatement(n)) {
      const taken = (await this.test(n.expression)) ? n.thenStatement : n.elseStatement
      if (taken) await this.statement(taken)
      return
    }
    if (ts.isVariableStatement(n)) {
      if (n.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return
      if (!(n.declarationList.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)) || n.declarationList.flags & ts.NodeFlags.Using)
        throw new Unsupported("Hoisted var or using binding.")
      for (const d of n.declarationList.declarations) await this.bind(d.name, d.initializer ? await this.value(d.initializer) : undefinedValue)
      return
    }
    if (ts.isExpressionStatement(n)) {
      await this.value(n.expression)
      return
    }
    if (ts.isExportAssignment(n)) {
      await this.value(n.expression)
      return
    }
    if (
      ts.isFunctionDeclaration(n) ||
      ts.isInterfaceDeclaration(n) ||
      ts.isTypeAliasDeclaration(n) ||
      ts.isExportDeclaration(n) ||
      ts.isImportDeclaration(n) ||
      ts.isEmptyStatement(n)
    )
      return
    throw new Unsupported("Unmodeled statement " + ts.SyntaxKind[n.kind] + ".")
  }

  private key(v: Value): string {
    if (v.kind === "scalar" && !v.variation) return String(v.value)
    throw new Unsupported("Nonconstant property key.")
  }

  private async test(n: Expression): Promise<boolean> {
    const condition = this.truth(await this.value(n))
    this.trace.push("branch@" + n.getStart() + "=" + String(condition))
    return condition
  }

  private async value(n: Expression): Promise<Value> {
    return unskip(await this.evaluate(n))
  }

  private async evaluate(n: Expression): Promise<Value> {
    const { ts } = this
    const k = ts.SyntaxKind
    if (++this.steps > 2048) throw new Unsupported("Expression budget exhausted.")
    if (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isSatisfiesExpression(n) || ts.isTypeAssertionExpression(n)) return await this.value(n.expression)
    if (ts.isNonNullExpression(n)) return await this.evaluate(n.expression)
    if (ts.isIdentifier(n)) return await this.identifier(n)
    if (ts.isStringLiteralLike(n)) return scalar(n.text)
    if (ts.isNumericLiteral(n)) return scalar(Number(n.text))
    if (n.kind === k.NullKeyword) return scalar(null)
    if (n.kind === k.TrueKeyword || n.kind === k.FalseKeyword) return scalar(n.kind === k.TrueKeyword)
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return { kind: "local", fn: n }
    if (ts.isObjectLiteralExpression(n)) {
      const result = ref(false)
      for (const item of n.properties) {
        if (!ts.isPropertyAssignment(item) || !(ts.isIdentifier(item.name) || ts.isStringLiteralLike(item.name))) throw new Unsupported("Object method, spread or computed key.")
        this.write(result, item.name.text, await this.value(item.initializer))
      }
      return result
    }
    if (ts.isArrayLiteralExpression(n)) {
      const result = ref(true)
      for (const item of n.elements) result.fields.set(String(result.fields.size), await this.value(item))
      return result
    }
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n) || ts.isCallExpression(n)) {
      const base = await this.evaluate(n.expression)
      if (base.kind === "skip") return base
      if (n.questionDotToken && nullish(base)) return { kind: "skip", json: base.kind === "scalar" && base.json }
      if (ts.isCallExpression(n)) return await this.call(base, await mapAsync(n.arguments, async (a) => await this.value(a)), n)
      const member = this.read(base, ts.isPropertyAccessExpression(n) ? n.name.text : this.key(await this.value(n.argumentExpression)), n)
      return member.kind === "native" ? { ...member, receiver: base, member: n } : member
    }
    if (ts.isTypeOfExpression(n)) return scalar(typeOf(await this.value(n.expression)))
    if (ts.isVoidExpression(n)) {
      await this.value(n.expression)
      return undefinedValue
    }
    if (ts.isPrefixUnaryExpression(n) && n.operator === k.ExclamationToken) return scalar(!(await this.test(n.operand)))
    if (ts.isConditionalExpression(n)) return await this.value((await this.test(n.condition)) ? n.whenTrue : n.whenFalse)
    if (ts.isTemplateExpression(n)) {
      let result = n.head.text,
        unknown = false
      for (const span of n.templateSpans) {
        const part = this.stringify(await this.value(span.expression), span.expression)
        if (part.kind === "scalar" && !part.variation) result += String(part.value) + span.literal.text
        else unknown = true
      }
      return scalar(result, false, unknown ? "unknown" : undefined)
    }
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.kind
      if (op === k.EqualsToken) {
        const target = n.left
        if (ts.isIdentifier(target)) {
          const symbol = await this.program.symbolOf(target)
          const value = await this.value(n.right)
          const decl = symbol?.valueDeclaration
          if (decl && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && decl.parent.flags & ts.NodeFlags.Const)
            throw new Unsupported("Assignment to const.")
          if (symbol)
            for (let i = this.frames.length - 1; i >= 0; i--) {
              const frame = this.frames[i]!
              if (frame.has(symbol)) {
                frame.set(symbol, value)
                return value
              }
            }
        } else if (ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target)) {
          const receiver = await this.value(target.expression)
          const key = ts.isPropertyAccessExpression(target) ? target.name.text : this.key(await this.value(target.argumentExpression))
          const value = await this.value(n.right)
          this.write(receiver, key, value)
          return value
        }
        throw new Unsupported("Unknown assignment target.")
      }
      const left = await this.value(n.left)
      if (op === k.AmpersandAmpersandToken) return this.truth(left) ? await this.value(n.right) : left
      if (op === k.BarBarToken) return this.truth(left) ? left : await this.value(n.right)
      if (op === k.QuestionQuestionToken) return nullish(left) ? await this.value(n.right) : left
      const right = await this.value(n.right)
      if (op === k.CommaToken) return right
      if (op === k.InstanceOfKeyword && left.kind === "caught" && right.kind === "native" && ["Error", "TypeError", "SyntaxError"].includes(right.name))
        return scalar(right.name === "Error" || right.name === left.fault.exception)
      if (op === k.EqualsEqualsEqualsToken || op === k.ExclamationEqualsEqualsToken) return scalar(this.equal(left, right) === (op === k.EqualsEqualsEqualsToken))
      if ((op === k.EqualsEqualsToken || op === k.ExclamationEqualsToken) && (nullish(left) || nullish(right)))
        return scalar((nullish(left) && nullish(right)) === (op === k.EqualsEqualsToken))
      if (op === k.PlusToken && (typeOf(left) === "string" || typeOf(right) === "string")) {
        const a = this.stringify(left, n),
          b = this.stringify(right, n)
        return a.kind === "scalar" && b.kind === "scalar" && !a.variation && !b.variation ? scalar(String(a.value) + String(b.value)) : scalar("", false, "unknown")
      }
    }
    throw new Unsupported("Unmodeled expression " + k[n.kind] + ".")
  }
}
