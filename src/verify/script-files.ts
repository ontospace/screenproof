// Files that the script front end reads as implementations. Every command uses this one test.
import { languageOf } from "../lang/registry"

const DECLARATION = /\.d\.[cm]?ts$/i

/** True for a TypeScript or JavaScript implementation file. A declaration file has no runtime body. */
export const isScriptFile = (path: string): boolean => {
  const id = languageOf(path)?.id
  return (id === "ts" || id === "js") && !DECLARATION.test(path)
}
