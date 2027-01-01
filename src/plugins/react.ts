import * as portable from "../verify/react/portable"
import { makeReactPlugin } from "./react-source"

/** The browser entrypoint uses the same lowered React model and explicit
 * transition system as the Node plugin. No process or file I/O is required. */
export const reactPlugin = makeReactPlugin(portable, true)
