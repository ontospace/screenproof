// JavaScript, TypeScript and CSS: each class that a script adds with classList must occur in a selector.
// In your own package, import from "@ontoapp/screenproof/authoring".
import { definePlugin, defineSourceRule, type SourceCall, type SourceContext } from "../../../src/authoring/index"

type Expression = SourceCall["node"]["arguments"][number]

/** Class names anywhere in a selector, such as inside `:is()` and `:not()`. */
const classNames = (node: unknown): readonly string[] => {
  if (Array.isArray(node)) return node.flatMap(classNames)
  if (typeof node !== "object" || node === null) return []
  const { type, name } = node as { readonly type?: unknown; readonly name?: unknown }
  return type === "class" && typeof name === "string" ? [name] : Object.values(node).flatMap(classNames)
}

/** SMT-LIB string with one escape for each UTF-16 code unit, so a name cannot change the query. */
const smtString = (text: string): string => `"${Array.from({ length: text.length }, (_, i) => `\\u{${text.charCodeAt(i).toString(16)}}`).join("")}"`

/** Names that the call passes to DOMTokenList as new classes. */
const addedClasses = ({ file: { ts }, node }: SourceCall): readonly Expression[] => {
  const method = node.expression
  if (!ts.isPropertyAccessExpression(method) || !ts.isPropertyAccessExpression(method.expression) || method.expression.name.text !== "classList") return []
  switch (method.name.text) {
    case "add":
      return node.arguments
    case "toggle":
      return node.arguments.slice(0, 1)
    case "replace":
      return node.arguments.slice(1, 2)
    default:
      return []
  }
}

/** Lower a string expression to SMT. Each condition becomes a free Boolean, so the solver examines both branches. */
const lowerClass = async ({ checker }: SourceContext<"z3">, { file: { ts, unwrap } }: SourceCall, argument: Expression) => {
  const conditions: string[] = []
  const lower = async (raw: Expression, depth: number): Promise<string | undefined> => {
    const node = unwrap(raw)
    if (ts.isStringLiteralLike(node)) return smtString(node.text)
    if (ts.isConditionalExpression(node)) {
      const yes = await lower(node.whenTrue, depth)
      const no = await lower(node.whenFalse, depth)
      if (yes === undefined || no === undefined) return undefined
      conditions.push(`c${conditions.length}`)
      return `(ite ${conditions.at(-1)} ${yes} ${no})`
    }
    if (!ts.isIdentifier(node) || depth > 16) return undefined
    const declaration = (await checker.getSymbolAtLocation(node))?.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || !declaration.initializer) return undefined
    return ts.isVariableDeclarationList(declaration.parent) && declaration.parent.flags & ts.NodeFlags.Const ? await lower(declaration.initializer, depth + 1) : undefined
  }
  const value = await lower(argument, 0)
  return value === undefined ? undefined : { value, conditions }
}

export default definePlugin({
  name: "undefined-class",
  version: "1.0.0",
  languages: ["js", "ts", "css", "scss", "sass"],
  rules: [
    defineSourceRule({
      id: "example/undefined-class",
      title: "Each class that a script adds occurs in a stylesheet selector.",
      engine: "z3",
      trustBoundary: "classList.add, toggle and replace with constant names. Both branches of a condition are possible. A selector can name a class inside :not().",
      async check(source) {
        const { context, calls, smt2, unsupported } = source
        const sites = (await calls()).flatMap((call) => addedClasses(call).map((argument) => ({ call, argument })))
        if (sites.length === 0) return

        const defined = new Set<string>()
        let complete = true
        for (const path of context.files({ languages: ["css", "scss", "sass"] })) {
          const sheet = await context.source(path)
          switch (sheet.language) {
            case "css":
            case "scss":
            case "sass":
              for (const { selector } of sheet.stylesheet.rules) for (const name of classNames(selector.map(({ components }) => components))) defined.add(name)
              complete &&= sheet.issues.length === 0
              break
            default:
              complete = false
          }
        }
        for (const path of context.files({ languages: ["html", "vue", "svelte"] })) {
          complete = false
          unsupported(path, "This example does not read the styles in markup files.")
        }
        // The runner already reports each stylesheet that it could not read. A missing class is not certain then.
        if (!complete) return

        for (const { call, argument } of sites) {
          const added = await lowerClass(source, call, argument)
          if (added === undefined) {
            unsupported(call, "Cannot find all values of this class name.")
            continue
          }
          smt2(
            call,
            [
              "(set-logic ALL)",
              "(declare-const added String)",
              ...added.conditions.map((name) => `(declare-const ${name} Bool)`),
              `(assert (= added ${added.value}))`,
              ...(defined.size === 0 ? [] : [`(assert (not (or ${[...defined].map((name) => `(= added ${smtString(name)})`).join(" ")})))`]),
              "(check-sat)",
              "(get-model)",
            ].join("\n"),
            `No stylesheet selector has a class that ${argument.getText()} can add.`,
            { logic: "ALL" }
          )
        }
      },
    }),
  ],
})
