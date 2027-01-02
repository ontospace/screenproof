import { bindingLifetimes } from "./binding-lifetime"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import type { VueObligation } from "./extract"

interface SourceBinding {
  readonly isStore: boolean
  readonly usesRefHelper: boolean
}

const resolveSource = (program: ReactiveProgram, expression: TsExpression, seen = new Set<TsNode>()): SourceBinding | undefined => {
  const { ts, api, constant } = program.bindings
  const n = unwrapExpr(ts, expression)
  if (seen.has(n)) return undefined
  seen.add(n)
  const init = constant(n)
  if (init) return resolveSource(program, init, seen)
  if (!ts.isCallExpression(n)) return undefined
  const name = api(n.expression)
  if (name === "reactive" || name === "shallowReactive" || name === "readonly" || name === "shallowReadonly") return { isStore: false, usesRefHelper: false }
  if (name === "toRefs" || name === "storeToRefs") {
    const first = n.arguments[0]
    const binding = first !== undefined ? resolveSource(program, first, seen) : undefined
    if (binding === undefined || binding.isStore !== (name === "storeToRefs")) return undefined
    return { ...binding, usesRefHelper: true }
  }
  const factory = constant(n.expression)
  const define = factory === undefined ? undefined : unwrapExpr(ts, factory)
  if (define && ts.isCallExpression(define) && api(define.expression) === "defineStore") return { isStore: true, usesRefHelper: false }
  return undefined
}

export const extractVueDestructure = (program: ReactiveProgram, file: string, offset: number): readonly VueObligation[] => {
  const { ts, sf } = program.bindings
  const out: VueObligation[] = []
  let lifetimes: ReturnType<typeof bindingLifetimes> | undefined
  walkReactiveAst(ts, sf, (n) => {
    if (!ts.isVariableDeclaration(n) || !ts.isObjectBindingPattern(n.name) || n.initializer === undefined) return
    const binding = resolveSource(program, n.initializer)
    if (binding === undefined) return
    lifetimes ??= bindingLifetimes(program)
    for (const element of n.name.elements) {
      if (
        !ts.isIdentifier(element.name) ||
        element.dotDotDotToken !== undefined ||
        element.initializer !== undefined ||
        (element.propertyName !== undefined && !(ts.isIdentifier(element.propertyName) || ts.isStringLiteral(element.propertyName)))
      )
        continue
      const read = element.propertyName?.getText(sf) ?? element.name.text
      const lifetime = lifetimes(element)
      out.push({
        ruleId: "vue/reactive-destructure-loss",
        file,
        line: sf.getLineAndCharacterOfPosition(element.getStart()).line + offset + 1,
        subject: element.name.text,
        safe: binding.usesRefHelper || lifetime !== "retained",
        message: binding.usesRefHelper ? `The bound ref observes later replacements of "${read}".` : `Destructuring "${read}" captures its value at initialization.`,
        symbolic: { kind: "destructure", lifetime, steps: [binding] },
      })
    }
  })
  return out
}
