// The shared CSS engine with the full visitor interface, for CSS values that occur inside markup.
import { cssEngine } from "../css/engine"

type Lightning = Pick<typeof import("lightningcss"), "transform" | "transformStyleAttribute">

/** The CSS parser, or undefined when this platform has no build of it. */
export const lightning = (): Lightning | undefined => cssEngine() as Lightning | undefined
