import type { Atom, Binary, Unary } from "./symbolic-reactive-program"

export const unary = (op: Unary, value: Atom): Atom => {
  switch (op) {
    case "!":
      return !value
    case "-":
      return -Number(value)
    case "+":
      return Number(value)
    case "~":
      return ~Number(value)
    case "void":
      return undefined
    case "typeof":
      return typeof value
  }
}

export const binary = (op: Binary, left: Atom, right: Atom): Atom => {
  switch (op) {
    case "+":
      return typeof left === "string" || typeof right === "string" ? String(left) + String(right) : Number(left) + Number(right)
    case "-":
      return Number(left) - Number(right)
    case "*":
      return Number(left) * Number(right)
    case "/":
      return Number(left) / Number(right)
    case "%":
      return Number(left) % Number(right)
    case "**":
      return Number(left) ** Number(right)
    case "<":
      return typeof left === "string" && typeof right === "string" ? left < right : Number(left) < Number(right)
    case "<=":
      return typeof left === "string" && typeof right === "string" ? left <= right : Number(left) <= Number(right)
    case ">":
      return typeof left === "string" && typeof right === "string" ? left > right : Number(left) > Number(right)
    case ">=":
      return typeof left === "string" && typeof right === "string" ? left >= right : Number(left) >= Number(right)
    case "===":
      return left === right
    case "!==":
      return left !== right
    case "==":
    case "!=": {
      // ECMAScript abstract equality on primitives in this model.
      const nullish = (v: Atom) => v === null || v === undefined
      const equal = typeof left === typeof right ? left === right : nullish(left) || nullish(right) ? nullish(left) && nullish(right) : Number(left) === Number(right)
      return op === "==" ? equal : !equal
    }
    case "&&":
      return left && right
    case "||":
      return left || right
    case "??":
      return left ?? right
    case "&":
      return Number(left) & Number(right)
    case "|":
      return Number(left) | Number(right)
    case "^":
      return Number(left) ^ Number(right)
    case "<<":
      return Number(left) << Number(right)
    case ">>":
      return Number(left) >> Number(right)
    case ">>>":
      return Number(left) >>> Number(right)
    case ",":
      return right
  }
}

export const intrinsic = (name: string, args: readonly Atom[]): Atom => {
  switch (name) {
    case "Object.is":
      return Object.is(args[0], args[1])
    case "Array.isArray":
      return Array.isArray(args[0])
    case "Number.isNaN":
      return Number.isNaN(args[0])
    case "Number.isFinite":
      return Number.isFinite(args[0])
    case "Math.round":
      return Math.round(Number(args[0]))
    case "Math.abs":
      return Math.abs(Number(args[0]))
    case "Math.min":
      return Math.min(...args.map(Number))
    case "Math.max":
      return Math.max(...args.map(Number))
    case "Boolean":
      return Boolean(args[0])
    case "Number":
      return args.length === 0 ? 0 : Number(args[0])
    case "String":
      return args.length === 0 ? "" : String(args[0])
    default:
      throw new Error(`Unsupported intrinsic ${name}`)
  }
}
