export interface MockExactTransport {
  readonly commands: string[]
  readonly execute: (command: string) => Promise<string>
}

export const createMockExactTransport = (): MockExactTransport => {
  const commands: string[] = []
  let phase = "idle"
  let email = ""
  let clockMs = 0

  return {
    commands,
    execute: async (command) => {
      commands.push(command)
      if (command === "tree") {
        return JSON.stringify({
          platform: "desktop",
          viewportWidth: 1024,
          viewportHeight: 768,
          scrollWidth: 1024,
          clientWidth: 1024,
          controls: [
            { id: "email-input", label: "Email", x: 24, y: 80, width: 280, height: 40, occluded: false, disabled: false },
            { id: "pay-btn", label: "Pay now", x: 24, y: 140, width: 200, height: 48, occluded: false, disabled: false },
          ],
        })
      }
      if (command === "screenshot") return "png:checkout"
      if (command === "state") return JSON.stringify({ phase, email, clockMs })
      if (command.startsWith("tap ")) {
        if (command === "tap pay-btn") phase = "loading"
        return "ok"
      }
      if (command.startsWith("type ")) {
        email = command.slice(command.indexOf('"') + 1, -1)
        return "ok"
      }
      if (command.startsWith("clock +")) {
        clockMs += Number(command.slice("clock +".length))
        return "ok"
      }
      if (command === "clock settle") {
        if (phase === "loading") phase = "done"
        return "ok"
      }
      return "ok"
    },
  }
}
