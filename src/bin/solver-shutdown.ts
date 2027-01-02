import { closeCompiler } from "../lang/ts/client"
import { hasUnsettledSolverTasks } from "../verify/native-task"

const drain = (stream: NodeJS.WritableStream) =>
  new Promise<void>((resolve) => {
    stream.write("", () => resolve())
  })

// Only the standalone CLI owns its process. Keep the receipt and the
// command's true exit code if a native request cannot finish cancelling.
export const finishCommand = async (code: number): Promise<void> => {
  process.exitCode = code
  await closeCompiler().catch(() => undefined)
  if (!hasUnsettledSolverTasks()) return
  await Promise.all([drain(process.stdout), drain(process.stderr)])
  if (!hasUnsettledSolverTasks()) return
  const timer = setTimeout(() => {
    if (hasUnsettledSolverTasks()) process.exit(code)
  }, 250)
  timer.unref?.()
}
