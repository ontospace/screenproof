import express from "express"

const app = express()
/** @screenproof-persistence */ declare const db: { users: { create(data: { name: string }): Promise<{ id: string; name: string }> } }

app.get("/users/:id", (req, res) => {
  if (!req.params.id) {
    res.status(400).json({ error: "missing id" })
  }
  res.json({ id: req.params.id })
})

app.post("/users", async (req, res) => {
  const user = await db.users.create({ name: req.body.name })
  res.status(201).json(user)
})

export default app
