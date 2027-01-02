import { mapAsync } from "../../../lang/ts/async"
import type { Node, ParameterDeclaration, Type } from "../../../lang/ts"
import { callable, isRef, type Value } from "./model"
import { describe, type Runtime } from "./runtime"
import { buffer, newStream } from "./streams"
import type { Vm } from "./vm"

const stringSamples = ["two words", "sample", ""]
const numberSamples = [0, 1, 2, -1, 5, Number.NaN, Infinity, -0]

const forType = async (vm: Vm, type: Type, node: Node, name: string, nesting: number): Promise<Value> => {
  const r = vm.runtime
  const flags = r.ts.TypeFlags
  if (nesting > 6) return r.unsupported(node, "The entry input type exceeds the modeled nesting.")
  if (type.isUnion()) {
    const allowed = type.types.filter((item) => (item.flags & flags.Never) === 0)
    const selected = allowed[r.choose("entry union for " + name, allowed.length)]
    return selected === undefined ? undefined : await forType(vm, selected, node, name, nesting + 1)
  }
  if (type.isNumberLiteral() || type.isStringLiteral()) return type.value
  if ((type.flags & flags.BooleanLiteral) !== 0) return (await r.program.checker.typeToString(type)) === "true"
  if ((type.flags & flags.Boolean) !== 0) return r.choose("boolean parameter " + name, 2) === 1
  if ((type.flags & flags.String) !== 0) {
    const text = stringSamples[r.choose("string parameter " + name, stringSamples.length)]!
    return { kind: "text", open: true, parts: [{ text, argument: true }] }
  }
  if ((type.flags & flags.Number) !== 0) {
    r.issue(node, "An open number input is represented by binary64 samples.")
    return numberSamples[r.choose("number parameter " + name, numberSamples.length)]
  }
  if ((type.flags & flags.BigIntLiteral) !== 0) {
    return type.value as bigint
  }
  if ((type.flags & flags.BigInt) !== 0) {
    r.issue(node, "An open bigint input is represented by integer samples.")
    return [-1n, 0n, 1n, 2n][r.choose("bigint parameter " + name, 4)]
  }
  if ((type.flags & flags.Null) !== 0) return null
  if ((type.flags & (flags.Undefined | flags.Void | flags.Never)) !== 0) return undefined
  if (await r.program.checker.isTupleType(type)) {
    const tuple = type
    const items = await r.program.checker.getTypeArguments(tuple)
    if (tuple.tuple?.elementFlags.some((flag) => flag !== r.ts.ElementFlags.Required)) return r.unsupported(node, "This tuple input has optional or variadic elements.")
    return r.alloc("array", { items: await mapAsync(items, async (item, i) => await forType(vm, item, node, name + "[" + i + "]", nesting + 1)) })
  }
  if (await r.program.checker.isArrayType(type)) {
    const element = await r.program.checker.getIndexTypeOfType(type, r.ts.IndexKind.Number)
    if (element !== undefined) {
      r.issue(node, "The input array length is represented by finite samples.")
      const size = r.choose("array length for " + name, 4)
      return r.alloc("array", { items: await mapAsync(Array.from({ length: size }), async (_, i) => await forType(vm, element, node, name + "[" + i + "]", nesting + 1)) })
    }
  }
  return r.unsupported(node, "The entry input domain for " + name + " is outside the host projection.")
}

const hostParameter = async (vm: Vm, parameter: ParameterDeclaration): Promise<Value> => {
  const r = vm.runtime
  const type = parameter.type
  if (type === undefined || !r.ts.isTypeReferenceNode(type) || !r.ts.isIdentifier(type.typeName)) return undefined
  const symbol = await r.program.checker.getSymbolAtLocation(type.typeName)
  const from = symbol?.declarations?.find((decl) => r.ts.isImportSpecifier(decl))
  if (from === undefined || !r.ts.isImportSpecifier(from)) return undefined
  const imp = from.parent.parent.parent
  if (!r.ts.isImportDeclaration(imp) || !r.ts.isStringLiteralLike(imp.moduleSpecifier)) return undefined
  const module = imp.moduleSpecifier.text.replace(/^node:/, "")
  const name = from.propertyName?.text ?? from.name.text
  if (module === "buffer" && name === "Buffer") {
    r.issue(parameter, "An external Buffer is represented by one UTF-8 byte.")
    return buffer(vm, 1, "x")
  }
  if (module === "stream" && (name === "Writable" || name === "PassThrough")) {
    r.issue(parameter, "An externally supplied stream is explored as a fresh stream with a bounded write sink.")
    const options = r.alloc("object")
    const fields = r.object(options).fields
    fields.set("highWaterMark", 1)
    if (name === "Writable") {
      fields.set(
        "write",
        r.internal("internal sampled Writable sink", [], (args, node) => {
          const done = args[2]
          if (!callable(done)) return r.unsupported(node, "The stream did not supply a write completion callback.")
          r.enqueue("Check", done, [], node)
          return undefined
        })
      )
    }
    return newStream(vm, name, options, parameter)
  }
  return undefined
}

export const entryInputs = async (vm: Vm, value: Value): Promise<readonly Value[]> => {
  if (!callable(value) || value.kind !== "closure") return []
  const r = vm.runtime
  const inputs: Value[] = []
  for (const param of value.node.parameters) {
    if (r.ts.isIdentifier(param.name) && param.name.text === "this") continue
    if (param.dotDotDotToken !== undefined) return r.unsupported(param, "Rest input needs a modeled argument-count domain.")
    if ((param.initializer !== undefined || param.questionToken !== undefined) && r.choose("optional parameter " + param.name.getText(), 2) === 0) {
      inputs.push(undefined)
      continue
    }
    const native = await hostParameter(vm, param)
    inputs.push(native ?? (await forType(vm, await r.program.checker.getTypeAtLocation(param.name), param, param.name.getText(), 0)))
  }
  return inputs
}

export const describeInput = (r: Runtime, value: Value): unknown => {
  if (!isRef(value)) return describe(value)
  const entry = r.object(value)
  if (entry.items !== undefined) return entry.items.map((item) => describe(item))
  if (entry.stream !== undefined) return { stream: value.id, transport: entry.emitter?.transport, highWaterMark: entry.stream.highWaterMark }
  return describe(value)
}
