// Node built-in modules at run time. Portable bundles never name a Node module.
interface Builtins {
  readonly "node:fs": typeof import("node:fs")
  readonly "node:module": typeof import("node:module")
  readonly "node:path": typeof import("node:path")
  readonly "node:url": typeof import("node:url")
}

export const nodeBuiltin = <K extends keyof Builtins>(name: K): Builtins[K] | undefined => {
  const host = (globalThis as { readonly process?: { readonly getBuiltinModule?: (id: string) => unknown } }).process
  return host?.getBuiltinModule?.(name) as Builtins[K] | undefined
}
