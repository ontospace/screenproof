// lemmascript-exempt(io-adapter): Read-only loader for bundled skill/SKILL.md and skill/references/<topic>.md docs.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

/** Valid reference topics under `skill/references/`. */
export const SKILL_TOPICS = [
  "react",
  "expo",
  "vue",
  "svelte",
  "solid",
  "angular",
  "nextjs",
  "http",
  "db",
  "prisma",
  "effect",
  "exact",
  "pillars",
  "browser",
  "prove",
  "ci",
] as const
export type SkillTopic = (typeof SKILL_TOPICS)[number]

/** Locate the package `skill/` directory from either `src/bin/` or bundled `dist/bin/`. */
export const resolveSkillDir = (): string => {
  const here = dirname(fileURLToPath(import.meta.url))
  const candidates = [resolve(here, "../../skill"), resolve(here, "../skill"), resolve(process.cwd(), "skill")]
  return candidates.find((dir) => existsSync(join(dir, "SKILL.md"))) ?? candidates[0] ?? resolve(here, "../../skill")
}

export interface LoadedSkillDoc {
  readonly topic: SkillTopic | "overview"
  readonly path: string
  readonly content: string
}

const readExistingFile = (path: string, missingMessage: string): string => {
  if (!existsSync(path)) throw new Error(missingMessage)
  return readFileSync(path, "utf8")
}

const assertValidTopic = (topic: string): SkillTopic => {
  if (!(SKILL_TOPICS as readonly string[]).includes(topic)) {
    throw new Error(`Unknown skill topic "${topic}". Valid topics: ${SKILL_TOPICS.join(", ")}.`)
  }
  return topic as SkillTopic
}

/** Read `skill/SKILL.md` (no topic) or `skill/references/<topic>.md` strictly read-only. */
export const loadSkillDoc = (topic?: string): LoadedSkillDoc => {
  const skillDir = resolveSkillDir()
  if (topic === undefined || topic.length === 0) {
    const path = join(skillDir, "SKILL.md")
    return { topic: "overview", path, content: readExistingFile(path, `Skill overview not found at ${path}.`) }
  }
  const validTopic = assertValidTopic(topic)
  const path = join(skillDir, "references", `${validTopic}.md`)
  return { topic: validTopic, path, content: readExistingFile(path, `Skill reference "${validTopic}" not found at ${path}.`) }
}
