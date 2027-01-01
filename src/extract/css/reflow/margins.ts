import { plus, zero, type Dimension, type Geometry } from "./geometry"

export interface MarginStrut {
  readonly positive: Dimension
  readonly negative: Dimension
}

export interface FlowMargins {
  readonly before: MarginStrut
  readonly after: MarginStrut
  readonly through: boolean
}

export const margin = (geometry: Geometry, value: Dimension = zero): MarginStrut =>
  geometry.atMost(zero, value) ? { positive: value, negative: zero } : { positive: zero, negative: value }

export const mergeMargins = (geometry: Geometry, a: MarginStrut, b: MarginStrut): MarginStrut => ({
  positive: geometry.max(a.positive, b.positive),
  negative: geometry.min(a.negative, b.negative),
})

export const usedMargin = (strut: MarginStrut): Dimension => plus(strut.positive, strut.negative)
