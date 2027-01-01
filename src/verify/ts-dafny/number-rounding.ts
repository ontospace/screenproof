/** Exact binary64 addition, subtraction and multiplication of integral
 * operands. In binade [2^k,2^(k+1)), neighbouring floats are 2^(k-52)
 * apart for k>=52. Nearest-even rounding can cross the upper boundary.
 * Non-integral operands use the FP solver. Each caller must prove that its
 * exact result lies in the closed finite range before using this model.
 */
export const INTEGER_FLOAT_PRELUDE = {
  SpExactNumber: {
    deps: [],
    code: "function SpExactNumber(n: int): (result: int) requires -9007199254740992 <= n <= 9007199254740992 ensures result == n { n }",
  },
  // Largest integral base whose square is a safe integer.
  SpSafeSquare: {
    deps: [],
    code: "function SpSafeSquare(x: int): int requires -94906265 <= x <= 94906265 { x * x }",
  },
  SpIntegerSpacing: {
    deps: [],
    code: `function SpIntegerSpacing(n: nat): (step: nat)
  ensures step >= 1
  decreases n
  { if n < 9007199254740992 then 1 else 2 * SpIntegerSpacing(n / 2) }`,
  },
  SpNearestEven: {
    deps: [],
    code: `function SpNearestEven(n: nat, step: nat): nat
  requires step > 0
  { var lower := n / step;
    var twice := 2 * (n % step);
    if twice > step || (twice == step && lower % 2 == 1)
    then (lower + 1) * step else lower * step }`,
  },
  SpIntegralNumber: {
    deps: ["SpIntegerSpacing", "SpNearestEven"],
    code: `function SpIntegralNumber(n: int): (rounded: int)
  requires -${BigInt(Number.MAX_VALUE)} <= n <= ${BigInt(Number.MAX_VALUE)}
  ensures -9007199254740992 <= n <= 9007199254740992 ==> rounded == n
  { if -9007199254740992 <= n <= 9007199254740992 then n else
    var a := if n < 0 then -n else n;
    var step := if a < 18014398509481984 then 2 else SpIntegerSpacing(a);
    var magnitude := SpNearestEven(a, step);
    if n < 0 then -magnitude else magnitude }`,
  },
} as const
