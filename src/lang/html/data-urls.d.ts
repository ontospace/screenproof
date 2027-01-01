// data-urls has no type declarations. This is the part of its interface that Screenproof uses.
declare module "data-urls" {
  interface DataUrl {
    readonly mimeType: { readonly essence: string; readonly parameters: ReadonlyMap<string, string>; toString(): string }
    readonly body: Uint8Array
  }
  /** Returns null when the input is not a valid data: URL. */
  const parseDataUrl: (url: string) => DataUrl | null
  export default parseDataUrl
}
