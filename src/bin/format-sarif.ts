// SARIF 2.1.0 serializer mapping VerificationReceipt findings and catalog metadata to OASIS SARIF schema.
import type { ReceiptFinding, VerificationReceipt } from "../receipt"
import { findRuleById } from "./catalog"
import { getCliVersion } from "./cli-args"
import { parseFindingLocation, stripRedundantCounterexample } from "./format"

export interface SarifLocation {
  readonly physicalLocation: {
    readonly artifactLocation: { readonly uri: string }
    readonly region?: {
      readonly startLine: number
      readonly startColumn?: number
      readonly endLine?: number
      readonly endColumn?: number
    }
  }
}

export interface SarifCodeFlow {
  readonly threadFlows: readonly [
    {
      readonly locations: readonly [
        {
          readonly location: {
            readonly message: { readonly text: string }
          }
        },
      ]
    },
  ]
}

export interface SarifResult {
  readonly ruleId: string
  readonly level: "error" | "warning" | "note"
  readonly message: { readonly text: string }
  readonly locations: readonly SarifLocation[]
  readonly codeFlows?: readonly SarifCodeFlow[]
  readonly properties?: { readonly proofLevel: string }
}

export interface SarifRuleDescriptor {
  readonly id: string
  readonly name: string
  readonly shortDescription: { readonly text: string }
  readonly fullDescription: { readonly text: string }
  readonly help: { readonly text: string }
  readonly defaultConfiguration: { readonly level: "error" | "warning" | "note" }
  readonly properties?: { readonly tags: readonly string[]; readonly proofLevel: string }
}

export interface SarifLog {
  readonly $schema: string
  readonly version: "2.1.0"
  readonly runs: readonly [
    {
      readonly tool: {
        readonly driver: {
          readonly name: "screenproof"
          readonly version: string
          readonly informationUri: string
          readonly rules: readonly SarifRuleDescriptor[]
        }
      }
      readonly results: readonly SarifResult[]
    },
  ]
}

const SARIF_SCHEMA = "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/main/sarif-2.1/schema/sarif-schema-2.1.0.json"

const parseSarifLocation = (raw: string): { readonly uri: string; readonly line?: number; readonly col?: number } => {
  const parsed = parseFindingLocation(raw)
  return {
    uri: parsed.file.replaceAll("\\", "/"),
    ...(parsed.line !== undefined ? { line: parsed.line } : {}),
    ...(parsed.col !== undefined ? { col: parsed.col } : {}),
  }
}

const toSarifLevel = (sev: ReceiptFinding["severity"]): "error" | "warning" | "note" => {
  if (sev === "error") return "error"
  if (sev === "warning") return "warning"
  return "note"
}

const buildRuleDescriptor = (ruleId: string): SarifRuleDescriptor => {
  const entry = findRuleById(ruleId)
  if (entry === undefined) {
    return {
      id: ruleId,
      name: ruleId,
      shortDescription: { text: ruleId },
      fullDescription: { text: `Screenproof rule ${ruleId}.` },
      help: { text: `Run \`screenproof explain ${ruleId}\` for details.` },
      defaultConfiguration: { level: "warning" },
    }
  }
  const level = entry.defaultSeverity === "error" ? "error" : entry.defaultSeverity === "warn" ? "warning" : "note"
  return {
    id: entry.id,
    name: entry.id,
    shortDescription: { text: entry.title },
    fullDescription: { text: entry.summary },
    help: { text: entry.remediation },
    defaultConfiguration: { level },
    properties: {
      tags: [entry.category, entry.pack, entry.preset],
      proofLevel: entry.proofLevel,
    },
  }
}

/** Convert a `VerificationReceipt` into a valid SARIF 2.1.0 JSON log object. */
export const toSarifLog = (receipt: VerificationReceipt, findings: readonly ReceiptFinding[] = receipt.findings): SarifLog => {
  const seenRuleIds = new Set<string>()
  const rules: SarifRuleDescriptor[] = []
  const results: SarifResult[] = []

  for (const f of findings) {
    if (!seenRuleIds.has(f.code)) {
      seenRuleIds.add(f.code)
      rules.push(buildRuleDescriptor(f.code))
    }
    const parsed = parseSarifLocation(f.location)
    const startLine = parsed.line
    const startColumn = f.column ?? parsed.col
    const region =
      startLine !== undefined
        ? {
            startLine,
            ...(startColumn !== undefined && startColumn >= 1 ? { startColumn } : {}),
            ...(f.endLine !== undefined && f.endLine >= startLine ? { endLine: f.endLine } : {}),
            ...(f.endColumn !== undefined && f.endColumn >= 1 ? { endColumn: f.endColumn } : {}),
          }
        : undefined
    const cleanMessage = stripRedundantCounterexample(f.message, f.counterexample)
    const traceParts: string[] = []
    if (f.counterexample !== undefined && !cleanMessage.toLowerCase().includes(f.counterexample.toLowerCase())) {
      traceParts.push(`Counterexample: ${f.counterexample}`)
    }
    if (f.replayToken !== undefined) traceParts.push(`Replay token: ${f.replayToken}`)
    const codeFlows: readonly SarifCodeFlow[] | undefined =
      traceParts.length > 0
        ? [
            {
              threadFlows: [
                {
                  locations: [
                    {
                      location: { message: { text: traceParts.join(" | ") } },
                    },
                  ],
                },
              ],
            },
          ]
        : undefined

    const proofLevel = f.level ?? findRuleById(f.code)?.proofLevel ?? "ast-pattern"
    results.push({
      ruleId: f.code,
      level: toSarifLevel(f.severity),
      message: { text: cleanMessage },
      locations: [
        {
          physicalLocation: {
            artifactLocation: { uri: parsed.uri },
            ...(region !== undefined ? { region } : {}),
          },
        },
      ],
      ...(codeFlows !== undefined ? { codeFlows } : {}),
      properties: { proofLevel },
    })
  }

  return {
    $schema: SARIF_SCHEMA,
    version: "2.1.0",
    runs: [
      {
        tool: {
          driver: {
            name: "screenproof",
            version: getCliVersion(),
            informationUri: "https://onto.space/screenproof",
            rules,
          },
        },
        results,
      },
    ],
  }
}

/** Serialize a `VerificationReceipt` as formatted SARIF 2.1.0 JSON text. */
export const formatSarifReceipt = (receipt: VerificationReceipt, findings: readonly ReceiptFinding[] = receipt.findings): string =>
  `${JSON.stringify(toSarifLog(receipt, findings), null, 2)}\n`
