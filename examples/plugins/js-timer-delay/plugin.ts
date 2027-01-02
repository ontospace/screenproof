// JavaScript only: a timer delay must fit in a signed 32-bit integer. A longer delay overflows and the timer fires at once.
// In your own package, import from "@ontoapp/screenproof/authoring".
import { definePlugin, defineSourceRule, le } from "../../../src/authoring/index"

const MAX_DELAY = 2 ** 31 - 1

export default definePlugin({
  name: "js-timer-delay",
  version: "1.0.0",
  languages: ["js"],
  rules: [
    defineSourceRule({
      id: "example/timer-delay-overflow",
      title: "A setTimeout delay must fit in a signed 32-bit integer.",
      engine: "z3",
      trustBoundary: "Direct calls to the global setTimeout in JavaScript files. Aliases and window.setTimeout are not followed.",
      async check({ calls, checker, context, files, prove }) {
        const inScope = new Set(context.files())
        const sources = new Set(files.map((file) => file.sourceFile))
        for (const call of await calls()) {
          const { file, node } = call
          const { ts } = file
          if (!inScope.has(file.path) || !ts.isIdentifier(node.expression) || node.expression.text !== "setTimeout") continue
          // A project declaration with this name is not the global function.
          const symbol = await checker.getSymbolAtLocation(node.expression)
          if (symbol?.declarations?.some((declaration) => sources.has(declaration.getSourceFile()))) continue
          // Without a delay argument, the delay is zero.
          if (node.arguments.length < 2 && !node.arguments.some(ts.isSpreadElement)) continue
          // `integer` lowers the expression. An expression that it cannot lower exactly gives an inconclusive result.
          prove(call, le(await call.integer(1), MAX_DELAY), "This delay overflows 32 bits, so the timer fires at once.")
        }
      },
    }),
  ],
})
