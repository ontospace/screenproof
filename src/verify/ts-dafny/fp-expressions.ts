import { compareOrdinal, fpStringLength, fpTextCall } from "./fp-string-ops"
import { isFpText, type FpInputs } from "./fp-inputs"
import { emitExtremum, emitRemainder, fpPredicate, fpUnary } from "./fp-numeric"
import { FALSE, NULL, TRUE, UNDEFINED, UNKNOWN, boolLiteral, numberLiteral, type FpBool, type FpNum, type FpTerms, type FpValue } from "./fp-terms"
import type { IrBinOp, IrExpr } from "./types"

export type FpEnv = ReadonlyMap<string, FpValue>
export interface FpScope {
  readonly vars: FpEnv
  readonly initial: FpEnv
  readonly result?: FpValue
  readonly stack: readonly string[]
  readonly inCall?: true
}
type FpInvoke = (name: string, args: readonly FpValue[], under: FpBool, stack: readonly string[]) => FpValue | undefined
type FpUnsupported = (under: FpBool, reason: string) => void
type FpAssert = (under: FpBool, condition: FpBool, detail: string) => void
type NumOp = "+" | "-" | "*" | "/" | "%"
type OrderOp = "<" | "<=" | ">" | ">="
const relation: Readonly<Record<OrderOp, string>> = { "<": "fp.lt", "<=": "fp.leq", ">": "fp.gt", ">=": "fp.geq" }
const arithmetic: Readonly<Record<Exclude<NumOp, "%">, string>> = { "+": "fp.add", "-": "fp.sub", "*": "fp.mul", "/": "fp.div" }
const zero = numberLiteral(0)
const one = numberLiteral(1)
const nan = numberLiteral(NaN)

export class FpExpressions {
  constructor(
    readonly terms: FpTerms,
    private readonly inputs: FpInputs,
    private readonly constants: ReadonlyMap<string, IrExpr>,
    private readonly tick: () => void,
    private readonly invoke: FpInvoke,
    private readonly unsupported: FpUnsupported,
    private readonly undefinedAccess: FpUnsupported,
    private readonly assert: FpAssert,
    private readonly tags: ReadonlyMap<string, { readonly field: string; readonly tag: string | number | boolean }>
  ) {}

  private fail(under: FpBool, reason: string): FpValue {
    this.unsupported(under, reason)
    return UNKNOWN
  }

  private absent(under: FpBool, operation: string): FpValue {
    this.undefinedAccess(under, operation)
    return UNKNOWN
  }

  private branch(value: FpValue, under: FpBool, action: (value: FpValue, under: FpBool) => FpValue): FpValue {
    this.tick()
    if (under.literal === false) return UNKNOWN
    if (value.kind !== "choice") return value.kind === "unknown" ? UNKNOWN : action(value, under)
    const { cond, yes, no } = value
    const known = this.terms.implies(under, cond)
    if (known === true) return this.branch(yes, under, action)
    if (known === false) return this.branch(no, under, action)
    return this.terms.select(cond, this.branch(yes, this.terms.and(under, cond), action), this.branch(no, this.terms.and(under, this.terms.not(cond)), action))
  }

  boolean(value: FpValue, under: FpBool, coerce = false): FpBool {
    if (value.kind === "bool") return value
    const resolved = this.branch(value, under, (choice, when) => {
      if (choice.kind === "bool") return choice
      if (!coerce) return this.fail(when, "a contract expression did not produce a modeled Boolean")
      if (choice.kind === "num") return this.terms.bool(`(not (or (fp.isZero ${choice.text}) (fp.isNaN ${choice.text})))`)
      if (choice.kind === "null" || choice.kind === "undefined") return FALSE
      if (choice.kind === "string") return boolLiteral(choice.value.length > 0)
      if (isFpText(choice)) return this.terms.bool("(> (seq.len " + this.inputs.text(choice)! + ") 0)")
      if (choice.kind === "record" || choice.kind === "array" || choice.kind === "slice") return TRUE
      if (choice.kind === "input" && this.isObject(choice)) return TRUE
      return this.fail(when, "the Boolean coercion of a value is outside the Float64 model")
    })
    if (resolved.kind === "bool") return resolved
    if (resolved.kind === "choice") {
      const { cond, yes, no } = resolved
      const known = this.terms.implies(under, cond)
      if (known === true) return this.boolean(yes, under, coerce)
      if (known === false) return this.boolean(no, under, coerce)
      const yesValue = this.boolean(yes, this.terms.and(under, cond), coerce)
      const noValue = this.boolean(no, this.terms.and(under, this.terms.not(cond)), coerce)
      return this.terms.bool(`(ite ${cond.text} ${yesValue.text} ${noValue.text})`)
    }
    return this.terms.placeholder("bool")
  }

  numeric(value: FpValue, under: FpBool): FpNum {
    if (value.kind === "num") return value
    const resolved = this.branch(value, under, (choice, when) => {
      if (choice.kind === "num") return choice
      if (choice.kind === "null") return zero
      if (choice.kind === "undefined") return nan
      if (choice.kind === "bool") return this.terms.select(choice, one, zero)
      if (choice.kind === "string") return numberLiteral(Number(choice.value))
      return this.fail(when, "the numeric coercion of a value is outside the Float64 model")
    })
    if (resolved.kind === "num") return resolved
    if (resolved.kind === "choice") {
      const { cond, yes, no } = resolved
      const known = this.terms.implies(under, cond)
      if (known === true) return this.numeric(yes, under)
      if (known === false) return this.numeric(no, under)
      const yesValue = this.numeric(yes, this.terms.and(under, cond))
      const noValue = this.numeric(no, this.terms.and(under, this.terms.not(cond)))
      return this.terms.num(`(ite ${cond.text} ${yesValue.text} ${noValue.text})`)
    }
    return this.terms.placeholder("num")
  }

  compare(op: OrderOp, a: FpNum, b: FpNum): FpBool {
    this.terms.enclosures.monotone.compare(op, a, b)
    if (a.natural && b.literal === 0 && (op === ">=" || op === "<")) return boolLiteral(op === ">=")
    if (b.natural && a.literal === 0 && (op === "<=" || op === ">")) return boolLiteral(op === "<=")
    const order = compareOrdinal(op, a, b)
    if (order !== undefined) return this.terms.bool(order)
    return this.terms.bool(`(${relation[op]} ${a.text} ${b.text})`)
  }

  private isObject(value: FpValue): boolean {
    if (value.kind === "record" || value.kind === "array" || value.kind === "slice") return true
    if (value.kind !== "input") return false
    const kind = value.type.kind
    return kind === "named" || kind === "seq" || kind === "tuple" || kind === "map" || kind === "set"
  }

  private equality(left: FpValue, right: FpValue, under: FpBool, kind: "same-value" | "strict" | "loose"): FpValue {
    return this.branch(left, under, (a, leftPath) =>
      this.branch(right, leftPath, (b, when) => {
        if (a.kind === "num" && b.kind === "num") {
          const order = kind === "same-value" ? undefined : compareOrdinal("=", a, b)
          if (order !== undefined) return this.terms.bool(order)
          const op = kind === "same-value" ? "=" : "fp.eq"
          return this.terms.bool(`(${op} ${a.text} ${b.text})`)
        }
        if (a.kind === "bool" && b.kind === "bool") return this.terms.bool(`(= ${a.text} ${b.text})`)
        if (a.kind === "string" && b.kind === "string") return boolLiteral(a.value === b.value)
        if (isFpText(a) && isFpText(b)) {
          const left = this.inputs.text(a)!
          const right = this.inputs.text(b)!
          return left === right ? TRUE : this.terms.bool("(= " + left + " " + right + ")")
        }
        if (a.kind === "null" || a.kind === "undefined" || b.kind === "null" || b.kind === "undefined") {
          const bothNullish = (a.kind === "null" || a.kind === "undefined") && (b.kind === "null" || b.kind === "undefined")
          if ((a.kind === "input" && a.type.kind === "unknown") || (b.kind === "input" && b.type.kind === "unknown")) {
            return this.fail(when, "nullish equality with an untyped input")
          }
          return boolLiteral(a.kind === b.kind || (kind === "loose" && bothNullish))
        }
        if (this.isObject(a) && this.isObject(b)) {
          if (a === b) return TRUE
          if (a.kind !== "input" || b.kind !== "input") return FALSE
          if (JSON.stringify(a.location) === JSON.stringify(b.location)) return TRUE
          return this.fail(when, "identity between distinct input locations needs a reference model")
        }
        if (kind !== "loose" && (isFpText(a) || isFpText(b)) && !(a.kind === "input" && a.type.kind === "unknown") && !(b.kind === "input" && b.type.kind === "unknown"))
          return FALSE
        if (a.kind === "input" || b.kind === "input") return this.fail(when, "equality with an unmodeled input value")
        if (kind !== "loose") return FALSE
        if (this.isObject(a) || this.isObject(b)) return this.fail(when, "loose reference equality may invoke user coercion")
        return this.terms.bool(`(fp.eq ${this.numeric(a, when).text} ${this.numeric(b, when).text})`)
      })
    )
  }

  private binary(op: IrBinOp, a: FpValue, b: FpValue, under: FpBool, strict: boolean): FpValue {
    if (op === "==" || op === "!=") {
      const equal = this.equality(a, b, under, strict ? "strict" : "loose")
      return op === "==" ? equal : this.terms.not(this.boolean(equal, under))
    }
    if (op === "<==>") return this.terms.bool(`(= ${this.boolean(a, under).text} ${this.boolean(b, under).text})`)
    return this.branch(a, under, (left, aPath) =>
      this.branch(b, aPath, (right, when) => {
        if (op === "in" || op === "!in" || op === "&&" || op === "||" || op === "==>") return this.fail(when, `unmodeled binary operation ${op}`)
        if (left.kind === "string" && right.kind === "string") {
          if (op === "+") return { kind: "string", value: left.value + right.value }
          if (op === "<") return boolLiteral(left.value < right.value)
          if (op === "<=") return boolLiteral(left.value <= right.value)
          if (op === ">") return boolLiteral(left.value > right.value)
          if (op === ">=") return boolLiteral(left.value >= right.value)
        }
        if (op === "+" && isFpText(left) && isFpText(right)) {
          const a = this.inputs.text(left)!
          const b = this.inputs.text(right)!
          const out = this.terms.utf16("(seq.++ " + a + " " + b + ")")
          this.assert(
            when,
            this.terms.bool("(<= (+ " + this.terms.lengthOf(a) + " " + this.terms.lengthOf(b) + ") 9007199254740991)"),
            "ECMAScript length limit for symbolic string concatenation"
          )
          return out
        }
        if (op === "+" && (isFpText(left) || isFpText(right))) return this.fail(when, "string concatenation needs a modeled conversion")
        const x = this.numeric(left, when)
        const y = this.numeric(right, when)
        if (op === "<" || op === "<=" || op === ">" || op === ">=") return this.compare(op, x, y)
        // Both evaluations have already happened in source order. RNE
        // addition and multiplication commute in the SMT Float64 sort
        // (including signed zeros and the single NaN), so share that
        // operation. Do not reorder a chain or fold JS equality on NaN.
        if (op === "%") return this.terms.numericOperation(emitRemainder(x.text, y.literal ?? y.text), op, x, y)
        const [a, b] = (op === "+" || op === "*") && x.text > y.text ? [y, x] : [x, y]
        return this.terms.numericOperation(`(${arithmetic[op]} RNE ${a.text} ${b.text})`, op, x, y)
      })
    )
  }

  private field(value: FpValue, name: string, under: FpBool): FpValue {
    return this.branch(value, under, (target, when) => {
      if (target.kind === "null" || target.kind === "undefined") return this.absent(when, `property .${name}`)
      if (target.kind === "record") {
        const field = target.fields.get(name)
        if (field !== undefined) return field
        if (target.base !== undefined) return this.field(target.base, name, when)
      }
      if (target.kind === "input") {
        const field = this.inputs.field(target, name)
        if (field !== undefined) return field
      }
      return this.fail(when, `required property .${name} is outside the modeled value or may be absent`)
    })
  }

  private length(value: FpValue, under: FpBool): FpValue {
    return this.branch(value, under, (target, when) => {
      if (target.kind === "null" || target.kind === "undefined") return this.absent(when, "collection length")
      if (target.kind === "array") return numberLiteral(target.elems.length)
      if (target.kind === "slice") return target.length
      if (target.kind === "string") return numberLiteral(target.value.length)
      if (isFpText(target)) return fpStringLength(this.terms, this.inputs.text(target)!)
      if (target.kind === "input") {
        const length = this.inputs.length(target)
        if (length !== undefined) return length
      }
      return this.fail(when, "unmodeled collection length")
    })
  }

  private index(target: FpValue, index: FpValue, under: FpBool): FpValue {
    return this.branch(target, under, (base, path) =>
      this.branch(index, path, (key, when) => {
        if (base.kind === "null" || base.kind === "undefined") return this.absent(when, "indexed access")
        if (key.kind === "string" && (base.kind === "record" || base.kind === "input")) return this.field(base, key.value, when)
        if (key.kind !== "num") return this.fail(when, "an array key requires a numeric index")
        if (base.kind === "input" && base.type.kind === "seq") {
          if (key.literal === undefined) {
            const valid = this.terms.and(
              this.terms.bool(fpPredicate.IsInteger!.smt(key.text)),
              this.terms.bool(`(fp.geq ${key.text} ${zero.text})`),
              this.terms.bool(`(fp.lt ${key.text} ${numberLiteral(4294967295).text})`)
            )
            this.unsupported(this.terms.and(when, this.terms.not(valid)), "a numeric property need not be an array index")
          }
          return this.inputs.index(base, key) ?? this.fail(when, "a numeric property need not be an array index")
        }
        if (key.literal === undefined) return this.fail(when, "a symbolic index needs an array model")
        const value = key.literal
        if (base.kind === "slice" && Number.isInteger(value) && value >= 0) {
          const sourceIndex = base.offset + value
          if (sourceIndex >= 4294967295) return UNDEFINED
          const inRange = this.compare("<", numberLiteral(value), base.length)
          return this.terms.select(inRange, this.index(base.source, numberLiteral(sourceIndex), this.terms.and(when, inRange)), UNDEFINED)
        }
        if (base.kind === "array" && Number.isInteger(value) && value >= 0) return base.elems[value] ?? UNDEFINED
        if (base.kind === "input") {
          const item = this.inputs.index(base, key)
          if (item !== undefined) return item
        }
        return this.fail(when, "unmodeled indexed access")
      })
    )
  }

  private slice(source: FpValue, start: FpValue | undefined, end: FpValue | undefined, under: FpBool): FpValue {
    return this.branch(source, under, (base, path) => {
      if (base.kind !== "array" && base.kind !== "slice" && !(base.kind === "input" && (base.type.kind === "seq" || base.type.kind === "tuple"))) {
        return this.fail(path, "array slicing needs an array receiver")
      }
      const len = this.length(base, path)
      const offset = start === undefined || start.kind === "undefined" ? 0 : start.kind === "num" ? start.literal : undefined
      if (len.kind !== "num" || offset === undefined || !Number.isInteger(offset) || offset < 0 || offset > 4294967295) {
        return this.fail(path, "array slicing needs a supported constant start")
      }
      let stop = len
      if (end !== undefined && end.kind !== "undefined" && !(end.kind === "num" && end.text === len.text)) {
        if (end.kind !== "num" || end.literal === undefined || !Number.isInteger(end.literal) || end.literal < 0 || end.literal > 4294967295) {
          return this.fail(path, "array slicing needs a supported constant end or the input length")
        }
        const bound = end.literal === 0 ? zero : end
        stop = this.terms.num(emitExtremum(false, len.text, bound.text))
      }
      // Lengths and offsets fit exactly in binary64. A slice preserves holes
      // and shallow element identity, while allocating a new outer array.
      const length = offset === 0 ? stop : this.terms.num(emitExtremum(true, zero.text, `(fp.sub RNE ${stop.text} ${numberLiteral(offset).text})`))
      return { kind: "slice", source: base, offset, length }
    })
  }

  private call(name: string, args: readonly FpValue[], under: FpBool, stack: readonly string[]): FpValue {
    const inlined = this.invoke(name, args, under, stack)
    if (inlined !== undefined) return inlined
    const [a, b, c] = args
    if (name === "SeqCopy" && args.length === 1 && a !== undefined) return this.slice(a, undefined, undefined, under)
    if (name === "SeqSlice" && args.length === 3 && a !== undefined) return this.slice(a, b, c, under)
    if (args.length === 1 && a !== undefined) {
      if (name === "Some") return a
      if (name === "OptionIsSome") return this.variant(a, "Some", under)
      if (name === "SpUtf16ExactString") {
        return this.branch(a, under, (value, when) => (isFpText(value) ? value : this.fail(when, "exact UTF-16 projection requires a present string")))
      }
      const predicate = Object.hasOwn(fpPredicate, name) ? fpPredicate[name] : undefined
      if (predicate !== undefined) {
        return this.branch(a, under, (arg, when) => {
          if (arg.kind === "num") {
            if (arg.natural && ["IsSafeInt", "IsInteger", "IsFinite", "IsNaN"].includes(name)) return boolLiteral(name !== "IsNaN")
            return this.terms.bool(predicate.smt(arg.text))
          }
          if (arg.kind === "input" && arg.type.kind === "unknown") return this.fail(when, "a Number predicate observes an untyped input")
          return FALSE
        })
      }
      const unary = Object.hasOwn(fpUnary, name) ? fpUnary[name] : undefined
      if (unary !== undefined) {
        const x = this.numeric(a, under)
        return this.terms.numericOperation(unary.smt(x.text), name, x)
      }
    }
    if (args.length === 2 && a !== undefined && b !== undefined) {
      if (name === "JsSameValue") return this.equality(a, b, under, "same-value")
      if (name === "SpUtf16StringEq") return this.equality(a, b, under, "strict")
      if (name === "MathMin" || name === "MathMax") {
        const x = this.numeric(a, under),
          y = this.numeric(b, under)
        return this.terms.numericOperation(emitExtremum(name === "MathMax", x.text, y.text), name, x, y)
      }
      if (name === "MapGet") {
        return this.branch(a, under, (map, when) =>
          map.kind === "input" && b.kind === "string" ? (this.inputs.mapGet(map, b.value) ?? this.fail(when, "unmodeled map key")) : this.fail(when, "unmodeled map access")
        )
      }
    }
    if (name === "SpUtf16MaybeStringEq" && args.length === 3 && a !== undefined && b !== undefined) {
      const strict = args[2]
      if (strict?.kind === "bool" && strict.literal !== undefined) return this.equality(a, b, under, strict.literal ? "strict" : "loose")
    }
    if (name.startsWith("Str") || name.startsWith("SpUtf16")) {
      const index = args.findIndex((x) => x.kind === "choice")
      if (index >= 0) return this.branch(args[index]!, under, (choice, when) => this.call(name, args.with(index, choice), when, stack))
      const result = fpTextCall(name, args, this.inputs)
      if (result !== undefined) return result
    }
    return this.fail(under, `unmodeled call to ${name}`)
  }

  private variant(value: FpValue, ctor: string, under: FpBool): FpValue {
    return this.branch(value, under, (arg, when) => {
      if (arg.kind === "input" && arg.type.kind === "unknown") return this.fail(when, "constructor check on an untyped input")
      if (ctor === "Some") return boolLiteral(arg.kind !== "null" && arg.kind !== "undefined")
      if (ctor === "None") return boolLiteral(arg.kind === "undefined")
      if (ctor === "Null") return boolLiteral(arg.kind === "null")
      if ((arg.kind === "record" || arg.kind === "input") && arg.variant !== undefined) return boolLiteral(arg.variant === ctor)
      return this.fail(when, `unmodeled constructor check ${ctor}`)
    })
  }

  evaluate(e: IrExpr, scope: FpScope, under: FpBool): FpValue {
    this.tick()
    if (under.literal === false) return UNKNOWN
    const get = (expr: IrExpr): FpValue => this.evaluate(expr, scope, under)
    const at = (cond: FpBool, expr: IrExpr): FpValue => this.evaluate(expr, scope, this.terms.and(under, cond))
    switch (e.kind) {
      case "int":
        return e.raw === undefined ? numberLiteral(e.value) : this.fail(under, "a BigInt literal needs a separate numeric domain")
      case "real":
        return numberLiteral(e.value)
      case "bool":
        return boolLiteral(e.value)
      case "string":
        return { kind: "string", value: e.value }
      case "null":
        return e.isUndefined === false ? NULL : UNDEFINED
      case "result":
        return scope.result ?? this.fail(under, "result is used before a return")
      case "var": {
        const binding = scope.vars.get(e.name)
        if (binding !== undefined) return binding
        const constant = this.constants.get(e.name)
        return constant === undefined ? this.fail(under, `unmodeled binding ${e.name}`) : this.evaluate(constant, { ...scope, vars: new Map() }, under)
      }
      case "old":
        return this.evaluate(e.expr, { ...scope, vars: scope.initial }, under)
      case "unop": {
        const value = get(e.expr)
        if (e.op === "!") return this.terms.not(this.boolean(value, under, true))
        const numeric = this.numeric(value, under)
        return numeric.literal === undefined ? this.terms.num(`(fp.neg ${numeric.text})`) : numberLiteral(-numeric.literal)
      }
      case "binop": {
        const left = get(e.left)
        if (e.op === "&&" || e.op === "||" || e.op === "==>") {
          const truth = this.boolean(left, under, e.op !== "==>")
          if (e.op === "&&") {
            const right = at(truth, e.right)
            return left.kind === "bool" && right.kind === "bool" ? this.terms.and(truth, right) : this.terms.select(truth, right, left)
          }
          if (e.op === "||") {
            const right = at(this.terms.not(truth), e.right)
            return left.kind === "bool" && right.kind === "bool" ? this.terms.or(truth, right) : this.terms.select(truth, left, right)
          }
          const right = at(truth, e.right)
          return this.terms.select(truth, right, TRUE)
        }
        const right = get(e.right)
        return e.snapshotEquality ? this.equality(left, right, under, "same-value") : this.binary(e.op, left, right, under, e.strict === true)
      }
      case "ternary": {
        const cond = this.boolean(get(e.cond), under, true)
        return this.terms.select(cond, at(cond, e.thenExpr), at(this.terms.not(cond), e.elseExpr))
      }
      case "let": {
        const value = get(e.value)
        const nested = { ...scope, vars: new Map(scope.vars).set(e.name, value) }
        let path = under
        for (const check of e.checks ?? []) {
          const term = this.boolean(this.evaluate(check, nested, path), path)
          this.assert(path, term, "check in an evaluated binding")
          path = this.terms.and(path, term)
        }
        return e.structuralView ? value : this.evaluate(e.body, nested, path)
      }
      case "field": {
        const target = get(e.target)
        // An IR option wrapper never allocates a new JavaScript object.
        return e.unwrapOption === true ? target : this.field(target, e.field, under)
      }
      case "index":
        return this.index(get(e.target), get(e.index), under)
      case "tupleItem":
        return this.index(get(e.target), numberLiteral(e.position), under)
      case "len":
        return this.length(get(e.target), under)
      case "seq":
      case "tuple":
        return { kind: "array", elems: e.elems.map(get) }
      case "record":
        return { kind: "record", fields: new Map(e.fields.map((field) => [field.name, get(field.value)])) }
      case "recordUpdate":
        return { kind: "record", base: get(e.base), fields: new Map(e.updates.map((field) => [field.name, get(field.value)])) }
      case "datatypeCtor": {
        const fields = new Map(e.args.map((field) => [field.name, get(field.value)]))
        const tag = this.tags.get(e.ctorName)
        if (tag !== undefined)
          fields.set(tag.field, typeof tag.tag === "string" ? { kind: "string", value: tag.tag } : typeof tag.tag === "number" ? numberLiteral(tag.tag) : boolLiteral(tag.tag))
        return { kind: "record", fields, variant: e.ctorName }
      }
      case "isVariant":
        return this.variant(get(e.target), e.ctorName, under)
      case "call":
        // Evaluate all arguments before inlining, including unused arguments.
        return this.call(e.name, e.args.map(get), under, scope.stack)
      default:
        return this.fail(under, `unmodeled Float64 IR expression ${e.kind}`)
    }
  }
}
