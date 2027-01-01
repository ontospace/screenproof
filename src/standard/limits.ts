import type { ReceiptFinding } from "../receipt"
import { emptyAnalysis } from "../kernel/analysis"
import { batch, packs } from "./define"

export const pushCapNote = (findings: ReceiptFinding[], capKind: "max-files" | "max-duration", target: string, fileCount: number): void => {
  findings.push({
    severity: "inconclusive",
    code: `cap/${capKind}`,
    location: target,
    message: `Scan stopped early after hitting --${capKind} cap (${fileCount} file(s) scanned).`,
  })
}

export const limits = batch("limits", packs("cli"), "runtime", async ({ project, capHit }) => {
  const findings: ReceiptFinding[] = []
  if (capHit) pushCapNote(findings, capHit, project.rootDir, project.files.length)
  return { ...emptyAnalysis(), findings }
})
