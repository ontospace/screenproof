// The Node adapter installs a solver. The portable flow analysis is shared.
import { runZ3Smt2 } from "../smt"
import { verifyPortableObjectFlow } from "./portable"
export type { ProtoClobberSourceInput, ProtoClobberOptions, ProtoClobberFinding, ProtoClobberReport } from "./portable"
export const verifyProtoClobber: typeof verifyPortableObjectFlow = async (sources, options = {}) => verifyPortableObjectFlow(sources, { solve: runZ3Smt2, ...options })
