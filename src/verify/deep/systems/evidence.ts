import type { ReceiptFinding } from "../../../receipt"

export const missingSystemEvidence = (fileName: string, line: number, code: string, message: string): ReceiptFinding => ({
  severity: "inconclusive",
  code: `deep/systems/${code}`,
  location: `${fileName}:${line}`,
  level: "unverified",
  message,
})
