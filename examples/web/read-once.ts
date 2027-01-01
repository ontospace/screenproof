/** A Fetch response body is a stream. Consume a clone for the second reader. */
export const readResponse = async (response: Response) => {
  const copy = response.clone()
  return [await response.text(), await copy.json()] as const
}
