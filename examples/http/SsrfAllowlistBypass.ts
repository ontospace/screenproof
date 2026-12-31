import express from "express"
import fs from "node:fs/promises"
import path from "node:path"

const app = express()

app.get("/proxy", async (req, res) => {
  const targetUrl = String(req.query.url)
  if (!targetUrl.startsWith("https://trusted.com")) {
    return res.status(403).json({ error: "disallowed host" })
  }
  const upstream = await fetch(targetUrl)
  res.send(await upstream.text())
})

app.get("/files", async (req, res) => {
  const baseDir = "/srv/uploads"
  const requested = String(req.query.path)
  const resolved = path.join(baseDir, requested)
  if (!resolved.startsWith(baseDir)) {
    return res.status(403).json({ error: "forbidden" })
  }
  const data = await fs.readFile(resolved, "utf8")
  res.send(data)
})

export default app
