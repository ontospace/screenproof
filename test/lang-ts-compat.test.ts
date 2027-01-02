import { expect, test } from "bun:test"
import * as ast from "tsrs/ast"
import * as compat from "../src/lang/ts/compat"

test("compat names resolve to real tsrs guards and enums", () => {
  for (const [name, value] of Object.entries(compat)) expect(value, name).toBeDefined()
  expect(compat.isParameter).toBe(ast.isParameterDeclaration)
  expect(compat.TypeFlags.Number).toBeGreaterThan(0)
  expect(compat.SymbolFlags.Alias).toBeGreaterThan(0)
})
