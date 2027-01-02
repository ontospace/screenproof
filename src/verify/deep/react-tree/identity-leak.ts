import { checksRule, runTreePass } from "./pass"
import { checkControls } from "./control-transitions"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { eligibleIdentities, checkIdentity } from "./identity-model"
const IDENTITY = "identity-leak-missing-key"
const CONTROL = "controlled-uncontrolled-transition"

export const verifyIdentityLeak = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(files, opts, "identity-leak", [IDENTITY, CONTROL], async (source, evidence) => {
    const seen = new Set<string>()
    for (const path of source.paths) {
      const origin = source.roots.find((root) => root.rt === path.root)
      if (origin === undefined) continue
      if (checksRule(opts, IDENTITY))
        for (const fiber of path.fibers)
          for (const subject of eligibleIdentities(path, fiber)) {
            const id = `${fiber.id}:${subject.id}`
            if (seen.has(id)) continue
            seen.add(id)
            await checkIdentity(origin, fiber, subject, opts, evidence)
          }
      if (checksRule(opts, CONTROL)) await checkControls(origin, path, opts, evidence)
    }
  })
