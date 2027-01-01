import { runZ3Smt2 } from "../smt"
import { verifySignalSource as verify } from "./portable"
export * from "./portable"
export const verifySignalSource: typeof verify = (source, options = {}) => verify(source, { solve: runZ3Smt2, ...options })
