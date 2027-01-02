import { runRenderSmt2 } from "./node-smt"
import { verifyHydration as verifyPortable, type HydrationOptions, type HydrationReport } from "./portable"

export { hasSsrCues } from "./portable"
export type { HydrationFinding, HydrationFindingCode, HydrationOptions, HydrationReport } from "./portable"

export const verifyHydration = async (source: string, opts: HydrationOptions = {}): Promise<HydrationReport> => verifyPortable(source, { ...opts, runZ3Smt2: runRenderSmt2 })
