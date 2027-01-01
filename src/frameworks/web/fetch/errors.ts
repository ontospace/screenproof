import { JavaScriptThrow, RecordValue } from "../nav/values"

export const errorObject = (name: string, message = "", role = name): RecordValue => {
  const error = new RecordValue(role)
  error.fields.set("name", name)
  error.fields.set("message", message)
  return error
}

export const runtimeThrow = (name: string): JavaScriptThrow => new JavaScriptThrow(errorObject(name), name)
