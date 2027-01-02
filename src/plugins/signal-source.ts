import { defineCompilerPlugin } from "../kernel/analysis"
import { isCodeRel } from "../verify/ast-utils"
import { verifySignalSource } from "../verify/signals/portable"
import { verifySources } from "./project-source"

const code = "core/signal-proof"

export const makeSignalPlugin = (solve?: typeof import("../verify/smt").runZ3Smt2) =>
  defineCompilerPlugin({
    name: "@ontoapp/screenproof/signals",
    version: "1.0.0",
    phase: "source",
    rules: [
      {
        id: code,
        title: "P29 SignalProof acyclicity, glitch freedom, and pure computed signals",
        category: "correctness",
        preset: "recommended",
        defaultSeverity: "error",
        proofLevel: "model-checked",
        trustBoundary: "Lowered reactive graph, reachable callbacks and the extracted scheduler update batches.",
        needs: solve ? ["ast", "model-checker", "smt"] : ["ast", "model-checker"],
        appliesTo: (p) => p.files.some(isCodeRel),
        pack: "core",
      },
    ],
    run: async (input) =>
      verifySources(input, code, async (source, { program, findings, proved }) => {
        const file = source.path
        const { report, extracted } = await verifySignalSource(source.code, {
          fileName: file,
          program,
          solve,
          skipSmt: input.skipSmt,
          signal: input.signal,
          timeoutMs: input.timeoutMs,
          cache: input.cache,
          sourceFile: program.getSourceFile(file)!,
        })
        if (extracted.framework === "unknown") return
        for (const finding of report.findings) {
          findings.push({
            code,
            location: file,
            severity: finding.severity === "warn" ? "warning" : finding.severity,
            message: finding.nodeId + " — " + finding.message,
            level: finding.severity === "inconclusive" ? "unverified" : (finding.level ?? report.proofLevel),
            meta: { nodeId: finding.nodeId, kind: finding.code },
            ...(finding.counterexample === undefined ? {} : { counterexample: finding.counterexample }),
          })
        }
        if (!report.complete && !report.findings.some((f) => f.severity === "inconclusive"))
          findings.push({
            code,
            location: file,
            severity: "inconclusive",
            level: "unverified",
            message: "The signal dependency graph or its updates could not be fully evaluated.",
          })
        if (!report.complete || !report.ok || report.findings.length || !extracted.graph.nodes.length) return
        proved.push({
          ruleId: code,
          file,
          subject: file,
          level: report.proofLevel,
          property: "Acyclic reactive graph and scheduler consistency for the lowered updates",
          detail: `${extracted.framework}, ${extracted.graph.scheduler}, ${extracted.graph.nodes.length} nodes and ${extracted.extractedUpdates.length} update batches.`,
        })
      }),
  })

export const signalSourcePlugin = makeSignalPlugin()
