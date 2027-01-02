// Preload: the compiler binary of this platform is not installed.
import { mock } from "bun:test"

const real = { ...(await import("tsrs/async")) }
await mock.module("tsrs/async", () => ({
  ...real,
  API: class {
    constructor() {
      throw new Error("The compiler binary is not installed")
    }
  },
}))
