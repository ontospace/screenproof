// lemmascript-exempt(io-adapter): Read-only loader for bundled skill/SKILL.md and skill/references/<topic>.md docs.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"

/** Valid reference topics under `skill/references/`. */
export const SKILL_TOPICS = ["react", "expo", "effect", "exact", "pillars", "browser", "prove", "ci"] as const
export type SkillTopic = (typeof SKILL_TOPICS)[number]

/** Locate the package `skill/` directory from either `src/bin/` or bundled `dist/bin/`. */
export const resolveSkillDir = (): string => {
  const here = dirname(fileURLToPath(import.meta.url))
  const candidates = [resolve(here, "../../skill"), resolve(here, "../skill"), resolve(process.cwd(), "skill")]
  const found = candidates.find((dir) => existsSync(join(dir, "SKILL.md")))
  return found ?? candidates[0] ?? resolve(here, "../../skill")
}

export interface LoadedSkillDoc {
  readonly topic: SkillTopic | "overview"
  readonly path: string
  readonly content: string
}

/** Read `skill/SKILL.md` (no topic) or `skill/references/<topic>.md` strictly read-only. */
export const loadSkillDoc = (topic?: string): LoadedSkillDoc => {
  const skillDir = resolveSkillDir()
  if (topic === undefined || topic.length === 0) {
    const path = join(skillDir, "SKILL.md")
    if (!existsSync(path)) throw new Error(`Skill overview not found at ${path}.`)
    return { topic: "overview", path, content: readFileSync(path, "utf8") }
  }
  if (!(SKILL_TOPICS as readonly string[]).includes(topic)) {
    throw new Error(`Unknown skill topic "${topic}". Valid topics: ${SKILL_TOPICS.join(", ")}.`)
  }
  const path = join(skillDir, "references", `${topic}.md`)
  if (!existsSync(path)) throw new Error(`Skill reference "${topic}" not found at ${path}.`)
  return { topic: topic as SkillTopic, path, content: readFileSync(path, "utf8") }
}
