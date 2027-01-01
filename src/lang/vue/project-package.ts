// Loads a compiler from the user's project, with the copy that Screenproof bundles as the fallback.
import { nodeBuiltin } from "../host"

const loaded = new Map<string, unknown>()

/** Load the first of `names` that the project at `root` has and `accepts` approves, else load the bundled copy. */
export const loadProjectPackage = <T>(names: readonly string[], root: string | undefined, accepts: (module: T) => boolean): T | undefined => {
  const module = nodeBuiltin("node:module")
  const path = nodeBuiltin("node:path")
  if (module === undefined || path === undefined) return undefined
  const base = path.resolve(root ?? ".")
  const key = `${names.join()}\0${base}`
  if (!loaded.has(key)) {
    const read = (load: NodeJS.Require): T | undefined => {
      for (const name of names) {
        try {
          const candidate = load(name) as T
          if (accepts(candidate)) return candidate
        } catch {
          // This package is absent or does not load. The next candidate decides.
        }
      }
      return undefined
    }
    loaded.set(key, read(module.createRequire(path.join(base, "package.json"))) ?? read(module.createRequire(import.meta.url)))
  }
  return loaded.get(key) as T | undefined
}

/** One style block of a single-file component. */
export interface SfcStyleBlock {
  readonly content: string
  /** Lowercase value of the lang attribute, or "css". */
  readonly lang: string
  readonly startOffset: number
  /** Line of the first content character, counted from 1. */
  readonly startLine: number
}

/** The reason why a compiler rejected a component, with the line that it named. */
export interface SfcRejection {
  readonly reason: string
  readonly line: number
}

export class SfcRejectedError extends Error {
  constructor(readonly rejection: SfcRejection) {
    super(rejection.reason)
    this.name = "SfcRejectedError"
  }
}
