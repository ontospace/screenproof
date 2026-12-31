/**
 * Incomplete prototype-pollution guard: blocks `"__proto__"` but leaves
 * `"constructor"` and `"prototype"` unguarded before a dynamic property write.
 */
export const mergeConfig = (target: Record<string, unknown>, patch: Record<string, unknown>): Record<string, unknown> => {
  for (const key of Object.keys(patch)) {
    if (key === "__proto__") continue
    target[key] = patch[key]
  }
  return target
}
