// lemmascript-exempt(io-adapter): P31 LensMigrateProof verifying bidirectional (up, down) storage migrations via Bayleaf/Dafny with EditLens runtime fallback.
import { verifyEditLens, type LensFinding } from "../../check/lenses/index"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { proveDafnyWithBayleaf, type BayleafBackend } from "../bayleaf"
import { emitDafnyFromHir } from "../emitter"
import { lowerTypeScriptToHir } from "../hir"

export type StorageKind = "localStorage" | "IndexedDB"

export interface StorageLensMigrationSpec<TV1 = Record<string, unknown>, TV2 = Record<string, unknown>> {
  readonly name: string
  readonly storageKind: StorageKind
  /** TypeScript module source exporting `V1`, `V2`, `up(s: V1): V2`, and `down(s: V2): V1`. */
  readonly source: string
  /** Optional runtime fallback functions used when Bayleaf/Dafny cannot prove the migration. */
  readonly runtimeUp?: (v1: TV1) => TV2
  readonly runtimeDown?: (v2: TV2) => TV1
  readonly sampleV1?: readonly TV1[]
  readonly sampleV2?: readonly TV2[]
  readonly bayleafBackend?: BayleafBackend
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly timeoutMs?: number
}

export interface LensMigrationReport {
  readonly ok: boolean
  readonly name: string
  readonly storageKind: StorageKind
  readonly proofLevel: ProofLevel
  readonly backendUsed: "bayleaf" | "property-fallback"
  readonly dfySource?: string
  readonly counterexample?: string
  readonly findings: readonly (
    | LensFinding
    | {
        readonly code: "round-trip-violation" | "unsupported-migration"
        readonly severity: "error" | "inconclusive"
        readonly subject: string
        readonly message: string
        readonly counterexample?: string
      }
  )[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const DEFAULT_LENS_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Browser storage quota and serialization",
    reason: "Proofs cover logical bidirectional (up, down) round-trips, not JSON/structured-clone byte limits.",
    mitigation: "Pair LensMigrateProof with quota handling and versioned storage envelopes.",
  },
]

const buildRoundTripDafny = (baseDfy: string, v1Type: string, v2Type: string, upName: string, downName: string): string => {
  const lemmas = [
    "",
    `lemma UpDownRoundTrip(s: ${v1Type})`,
    `  ensures ${downName}(${upName}(s)) == s`,
    "{",
    "}",
    "",
    `lemma DownUpRoundTrip(v: ${v2Type})`,
    `  ensures ${upName}(${downName}(v)) == v`,
    "{",
    "}",
    "",
  ]
  return `${baseDfy.trimEnd()}\n${lemmas.join("\n")}`
}

/**
 * Verify a P31 bidirectional `(up, down)` client storage migration (`localStorage` / `IndexedDB`).
 * Lowers TS source via `lowerTypeScriptToHir` -> `emitDafnyFromHir` -> `proveDafnyWithBayleaf`
 * for `UpDownRoundTrip` and `DownUpRoundTrip`, with honest runtime fallback to `verifyEditLens`.
 */
export const verifyStorageLensMigration = async <TV1 = Record<string, unknown>, TV2 = Record<string, unknown>>(
  spec: StorageLensMigrationSpec<TV1, TV2>
): Promise<LensMigrationReport> => {
  const hir = await lowerTypeScriptToHir(spec.source, `${spec.name}.ts`)
  const upFn = hir.functions.find((f) => f.name === "up")
  const downFn = hir.functions.find((f) => f.name === "down")
  const v1Type = upFn?.params[0]?.type.kind === "ref" ? upFn.params[0].type.name : undefined
  const v2Type = downFn?.params[0]?.type.kind === "ref" ? downFn.params[0].type.name : undefined

  const canEmitDafny = hir.unsupported.length === 0 && upFn !== undefined && downFn !== undefined && v1Type !== undefined && v2Type !== undefined

  if (canEmitDafny) {
    const emitted = emitDafnyFromHir(hir, { emitPreservationLemmas: false, emitLawLemmas: false })
    if (emitted.ok) {
      const dfySource = buildRoundTripDafny(emitted.dfy, v1Type, v2Type, upFn.name, downFn.name)
      const res = await proveDafnyWithBayleaf(dfySource, {
        fileName: `${spec.name}.dfy`,
        ruleId: `screenproof/lens/${spec.name}`,
        backend: spec.bayleafBackend ?? "auto",
        timeoutMs: spec.timeoutMs ?? 10_000,
        ...(spec.bayleafPath !== undefined ? { bayleafPath: spec.bayleafPath } : {}),
        ...(spec.z3Path !== undefined ? { z3Path: spec.z3Path } : {}),
      })
      if (res.status === "verified") {
        return {
          ok: true,
          name: spec.name,
          storageKind: spec.storageKind,
          proofLevel: "smt-proved",
          backendUsed: "bayleaf",
          dfySource,
          findings: [],
          receipts: res.receipt !== undefined ? [res.receipt] : [],
          trustBoundary: DEFAULT_LENS_TRUST_BOUNDARY,
        }
      }
      if (res.status === "sat") {
        return {
          ok: false,
          name: spec.name,
          storageKind: spec.storageKind,
          proofLevel: "smt-proved",
          backendUsed: "bayleaf",
          dfySource,
          ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
          findings: [
            {
              code: "round-trip-violation",
              severity: "error",
              subject: spec.name,
              message: `Bayleaf refuted bidirectional round-trip law for ${spec.storageKind} migration "${spec.name}".`,
              ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
            },
          ],
          receipts: [],
          trustBoundary: DEFAULT_LENS_TRUST_BOUNDARY,
        }
      }
    }
  }

  // Runtime fallback via EditLens property checker
  if (spec.runtimeUp !== undefined && spec.runtimeDown !== undefined && (spec.sampleV1?.length ?? 0) > 0 && (spec.sampleV2?.length ?? 0) > 0) {
    const lensRes = verifyEditLens<TV1, TV2>(
      {
        name: spec.name,
        get: spec.runtimeUp,
        put: (_source, view) => spec.runtimeDown!(view),
      },
      spec.sampleV1 ?? [],
      spec.sampleV2 ?? []
    )
    return {
      ok: lensRes.ok,
      name: spec.name,
      storageKind: spec.storageKind,
      proofLevel: lensRes.proofLevel,
      backendUsed: "property-fallback",
      findings: lensRes.findings,
      receipts: [],
      trustBoundary: [
        ...DEFAULT_LENS_TRUST_BOUNDARY,
        {
          surface: "Bayleaf/Dafny proof fallback",
          reason: hir.unsupported.length > 0 ? hir.unsupported.join("; ") : "Solver unavailable or inconclusive; fell back to EditLens sample checks.",
          mitigation: "Keep migration transforms in the HIR-supported pure subset for full Dafny round-trip proofs.",
        },
      ],
    }
  }

  return {
    ok: false,
    name: spec.name,
    storageKind: spec.storageKind,
    proofLevel: "property-checked",
    backendUsed: "property-fallback",
    findings: [
      {
        code: "unsupported-migration",
        severity: "inconclusive",
        subject: spec.name,
        message: hir.unsupported[0] ?? "Migration could not be proved with Bayleaf and no runtime fallback samples were supplied.",
      },
    ],
    receipts: [],
    trustBoundary: DEFAULT_LENS_TRUST_BOUNDARY,
  }
}
