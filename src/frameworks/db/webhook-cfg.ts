export { calleeName, isStrLit } from "./toctou-sql"

export const MUTATION_METHODS = new Set([
  "create",
  "createMany",
  "update",
  "updateMany",
  "upsert",
  "delete",
  "deleteMany",
  "insert",
  "save",
  "charge",
  "refund",
  "grantCredits",
  "creditAccount",
  "sendEmail",
  "enqueue",
  "fulfillOrder",
  "provision",
])
