import type { Node } from "../../../lang/ts"
import { Boundary } from "../nav/model"
import { Native, RecordValue, asPrimitive, type Value } from "../nav/values"
import { isCallable, type VM } from "../nav/vm"
import { containerTerm, policyList, validPolicyName, type PolicyContainer } from "./csp"
import { webError, TRUSTED, seq, term, textTerm, type PolicySink } from "./model"

export type TrustedKind = "Html" | "Script" | "ScriptUrl"
const methods: Readonly<Record<string, TrustedKind>> = { createHTML: "Html", createScript: "Script", createScriptURL: "ScriptUrl" }
const typeNames: Readonly<Record<TrustedKind, string>> = { Html: "TrustedHTML", Script: "TrustedScript", ScriptUrl: "TrustedScriptURL" }

export class TrustedValue extends RecordValue {
  constructor(
    readonly kind: TrustedKind,
    readonly text: string,
    readonly policyName: string
  ) {
    super(typeNames[kind])
  }
}

class PolicyValue extends RecordValue {
  constructor(
    readonly name: string,
    readonly callbacks: ReadonlyMap<string, Value>
  ) {
    super("TrustedTypePolicy")
  }
}

const toText = (value: Value, node: Node): string => (value instanceof TrustedValue ? value.text : String(asPrimitive(value, node)))

export class TrustedTypes {
  private readonly names = new Set<string>()
  private defaultPolicy: PolicyValue | undefined
  readonly factory = new RecordValue("TrustedTypePolicyFactory")

  constructor(
    private readonly vm: () => VM,
    private readonly sink: PolicySink,
    readonly container: PolicyContainer | undefined,
    readonly supports: boolean | undefined,
    readonly defaultKnown: boolean
  ) {}

  acceptsKind(kind: TrustedKind, value: Value): boolean {
    return value instanceof TrustedValue && value.kind === kind
  }

  async apply(input: Value, expected: TrustedKind, name: string, node: Node, compiles = false): Promise<string> {
    const container = this.container
    if (container === undefined || this.supports === undefined) {
      this.sink.issue(TRUSTED, node, "Declare the effective CSP policies and whether this browser implements Trusted Types.")
      throw new Boundary("The sink's Trusted Types enforcement context is unknown.", node)
    }
    const policies = policyList(container)
    const supplied = input instanceof TrustedValue ? input.kind : "Plain"
    const required = this.supports && policies.some((policy) => policy.enforce && policy.script)
    let converted: TrustedValue | undefined
    // Report-only policies may run the default callback before recording a mismatch.
    if (this.supports && supplied !== expected && policies.some((policy) => policy.script)) {
      if (!this.defaultKnown && this.defaultPolicy === undefined) throw new Boundary("The default Trusted Types policy has not been declared or lowered.", node)
      const callback = Object.keys(methods).find((key) => methods[key] === expected)!
      if (this.defaultPolicy !== undefined) converted = await this.convert(this.defaultPolicy, callback, [toText(input, node), typeNames[expected], name], node)
    }
    const csp = containerTerm(container)
    const typed = supplied === expected || converted?.kind === expected
    const data = {
      sink: name,
      supportsTypes: this.supports,
      policySource: container.kind,
      headers: policies.map(({ serialized, enforce }) => ({ serialized, enforce })),
      expected,
      supplied,
      suppliedPolicy: input instanceof TrustedValue ? input.policyName : null,
      converted: converted?.kind ?? "Plain",
      defaultPolicy: this.defaultPolicy?.name ?? null,
      value: toText(input, node).slice(0, 128),
    }
    this.sink.observe(
      TRUSTED,
      node,
      name,
      term("TrustedSinkPermitted", csp, this.supports, expected, supplied, converted?.kind ?? "Plain"),
      `The configured Trusted Types policy accepts the value for ${name}.`,
      `The configured Trusted Types policy rejects the value for ${name}.`,
      data
    )
    if (required && !typed) throw webError("TypeError")
    const source = converted?.text ?? toText(input, node)
    if (compiles) {
      if (name === "eval" && converted !== undefined) {
        const units = (text: string): string => seq(Array.from({ length: text.length }, (_, index) => text.charCodeAt(index)))
        const before = toText(input, node)
        this.sink.observe(
          TRUSTED,
          node,
          name + ":source",
          term("EvalSourceConforms", units(before), units(source)),
          "The default Trusted Types policy preserves the source text required by eval.",
          "The default Trusted Types policy changes eval source text, so compilation is rejected.",
          { ...data, originalCodeUnits: before.length, convertedCodeUnits: source.length }
        )
        if (before !== source) throw webError("EvalError")
      }
      this.compile(name, node)
    }
    return source
  }

  compile(name: string, node: Node): void {
    if (this.container === undefined || this.supports === undefined) throw new Boundary("String compilation needs the effective document policy.", node)
    const policies = policyList(this.container)
    const required = this.supports && policies.some((policy) => policy.enforce && policy.script)
    this.sink.observe(
      TRUSTED,
      node,
      name + ":compile",
      term("ScriptCompilationPermitted", containerTerm(this.container), this.supports),
      `The configured CSP permits string compilation for ${name}.`,
      `The configured CSP refuses string compilation for ${name}.`,
      { sink: name, headers: policies.map(({ serialized, enforce }) => ({ serialized, enforce })), typesRequired: required }
    )
    if (policies.some((policy) => policy.enforce && policy.denyEval && !(required && policy.trustedEval))) throw webError("EvalError")
  }

  private async convert(policy: PolicyValue, method: string, args: readonly Value[], node: Node): Promise<TrustedValue | undefined> {
    const callback = policy.callbacks.get(method)
    if (callback === undefined) return undefined
    const result = await this.vm().invoke(callback, args, node, policy)
    if (result === undefined || result === null) return undefined
    return new TrustedValue(methods[method]!, toText(result, node), policy.name)
  }

  private create(nameValue: Value, methodsValue: Value, node: Node): PolicyValue {
    if (!this.supports) throw webError("TypeError")
    if (this.container === undefined) throw new Boundary("The effective CSP policy list is unavailable during policy creation.", node)
    const name = String(asPrimitive(nameValue, node))
    if (!validPolicyName(name)) throw webError("TypeError")
    const policies = policyList(this.container)
    if (name === "default" && !this.defaultKnown && this.defaultPolicy === undefined) throw new Boundary("The existing default Trusted Types policy is unavailable.", node)
    const duplicate = this.names.has(name)
    this.sink.observe(
      TRUSTED,
      node,
      "trustedTypes.createPolicy",
      term("TrustedPolicyPermitted", containerTerm(this.container), textTerm(name), duplicate),
      "The configured CSP permits this Trusted Types policy creation.",
      "The configured CSP refuses this Trusted Types policy creation.",
      { policyName: name, duplicate, policySource: this.container.kind, headers: policies.map((policy) => policy.serialized) }
    )
    if (
      (name === "default" && duplicate) ||
      policies.some((policy) => policy.enforce && policy.trustedNames !== undefined && ((!policy.wildcard && !policy.trustedNames.has(name)) || (duplicate && !policy.duplicates)))
    )
      throw webError("TypeError")
    if (methodsValue !== undefined && (!(methodsValue instanceof RecordValue) || methodsValue.type !== "Object"))
      throw new Boundary("Trusted Types policy options need a modeled dictionary.", node)
    const methodsMap = new Map<string, Value>()
    if (methodsValue instanceof RecordValue) {
      for (const method of Object.keys(methods)) {
        const callback = methodsValue.fields.get(method)
        if (callback === undefined) continue
        if (!isCallable(callback)) throw webError("TypeError")
        methodsMap.set(method, callback)
      }
    }
    const policy = new PolicyValue(name, methodsMap)
    this.names.add(name)
    if (name === "default") this.defaultPolicy = policy
    return policy
  }

  read(target: Value, key: string): { value: Value } | undefined {
    if (target === this.factory) {
      if (key === "defaultPolicy") {
        if (!this.defaultKnown && this.defaultPolicy === undefined) throw new Boundary("The existing default Trusted Types policy is unavailable.")
        return { value: this.defaultPolicy ?? null }
      }
      if (key === "createPolicy")
        return {
          value: new Native("trustedTypes.createPolicy", async ([name, callbacks], node, self) => {
            if (self !== target) throw webError("TypeError")
            return this.create(name, callbacks, node)
          }),
        }
      const kind = key === "isHTML" ? "Html" : key === "isScript" ? "Script" : key === "isScriptURL" ? "ScriptUrl" : undefined
      if (kind)
        return {
          value: new Native(`trustedTypes.${key}`, async ([value], _node, self) => {
            if (self !== target) throw webError("TypeError")
            return this.acceptsKind(kind, value)
          }),
        }
    }
    if (target instanceof PolicyValue) {
      if (key === "name") return { value: target.name }
      if (Object.hasOwn(methods, key))
        return {
          value: new Native(`TrustedTypePolicy.${key}`, async (args, node, self) => {
            if (self !== target) throw webError("TypeError")
            const result = await this.convert(target, key, [toText(args[0], node), ...args.slice(1)], node)
            if (!result) throw webError("TypeError")
            return result
          }),
        }
    }
    if (target instanceof TrustedValue && (key === "toString" || key === "toJSON"))
      return {
        value: new Native(`${target.type}.${key}`, async (_args, _node, self) => {
          if (self !== target) throw webError("TypeError")
          return target.text
        }),
      }
    return undefined
  }
}
