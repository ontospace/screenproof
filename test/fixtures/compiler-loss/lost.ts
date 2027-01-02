// Preload: the compiler server dies before some requests. COMPILER_LOSSES gives how often that happens.
import { API } from "tsrs/async"

interface Client {
  readonly process?: { kill: (signal: string) => void }
}
let losses = Number(process.env.COMPILER_LOSSES ?? 1)
let requests = 0
const create = API.prototype.createSnapshot
API.prototype.createSnapshot = function (this: API, ...args: Parameters<typeof create>) {
  const server = (this as unknown as { client: Client }).client.process
  if (++requests >= 5 && losses > 0 && server !== undefined) {
    losses--
    server.kill("SIGKILL")
    process.stderr.write("compiler server killed\n")
  }
  return create.apply(this, args)
}
