import type { Action, BodyMethod } from "./stream-values"

const useBody = (body: Response | Request, method: BodyMethod): ReadableStream | Response | Request | Promise<unknown> => {
  switch (method) {
    case "clone":
      return body.clone()
    case "json":
      return body.json()
    case "text":
      return body.text()
    case "blob":
      return body.blob()
    case "arrayBuffer":
      return body.arrayBuffer()
    case "bytes":
      return body.bytes()
  }
}

export const nativeHistory = async (history: readonly Action[], role: "Response" | "Request", input?: Uint8Array<ArrayBuffer>) => {
  const initial = input ?? '{"model":true}'
  const body = role === "Response" ? new globalThis.Response(initial) : new globalThis.Request("https://screenproof.invalid/", { method: "POST", body: initial })
  const readers = new Map<number, ReadableStreamDefaultReader>()
  const bodyOperations: { readonly method: BodyMethod; readonly outcome: string }[] = []
  for (const event of history) {
    if (event.op === "Consume") {
      try {
        await useBody(body, event.method)
        bodyOperations.push({ method: event.method, outcome: "fulfilled" })
      } catch (error) {
        if (!(error instanceof TypeError || error instanceof SyntaxError)) throw error
        bodyOperations.push({ method: event.method, outcome: error.name })
      }
    } else if (event.op === "InternalLock") readers.set(-1, body.body!.getReader())
    else if (event.op === "Transfer") {
      const owner = body.body!.getReader()
      readers.set(-1, owner)
      await owner.read()
    } else if (event.op === "DirectCancel") await body.body!.cancel()
    else if (event.op === "Acquire") readers.set(event.reader, body.body!.getReader())
    else if (event.op === "Release") {
      readers.get(event.reader)?.releaseLock()
      readers.delete(event.reader)
    } else if (event.op === "Cancel") await readers.get(event.reader)?.cancel()
    else if ("reader" in event) await readers.get(event.reader)?.read()
  }
  return { readers, body, bodyOperations }
}

export const replayBody = async (
  history: readonly Action[],
  method: BodyMethod,
  role: "Response" | "Request",
  input?: Uint8Array<ArrayBuffer>
): Promise<Readonly<Record<string, unknown>> | undefined> => {
  const { readers, body, bodyOperations } = await nativeHistory(history, role, input)
  try {
    await useBody(body, method)
    return undefined
  } catch (error) {
    return error instanceof TypeError ? { error: error.name, locked: body.body?.locked, disturbed: body.bodyUsed, operation: method, role, history, bodyOperations } : undefined
  } finally {
    for (const reader of readers.values()) reader.releaseLock()
  }
}
