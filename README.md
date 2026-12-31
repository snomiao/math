# 2027 New Year Twin Prime Problem (Lean 4)

> **2027 年新年数学题**
> 已知 2027 与 2029 均为素数，证明存在无穷多个正整数 $n$，使得 $2027 + 2n$ 与 $2029 + 2n$ 均为素数。
> *本题仅需将已知结论适当推广，预计耗时 5 分钟至数百年。*

A playful yet mathematically rigorous Lean 4 + Mathlib formalization of the 2027 New Year math puzzle on branch `7202` (`2027` reversed).

## What Is 100% Machine-Verified (`NewYear2027/TwinPrime2027.lean`)

Every declaration in [`NewYear2027/TwinPrime2027.lean`](NewYear2027/TwinPrime2027.lean) compiles with **zero `sorry`** and **zero custom axioms** (checked by [`Audit.lean`](Audit.lean)):

1. **The Festive Premise (`n = 0`)**
   - `prime_2027 : Nat.Prime 2027`
   - `prime_2029 : Nat.Prime 2029`
   - `twin_prime_2027_2029 : Nat.Prime 2027 ∧ Nat.Prime 2029`

2. **First 10 Positive Witnesses & Exact Minimality**
   - Verified positive solutions `IsSolution n` (`0 < n ∧ Nat.Prime (2027 + 2 * n) ∧ Nat.Prime (2029 + 2 * n)`):

     | $n$ | $2027 + 2n$ | $2029 + 2n$ | $n \bmod 3$ | $n \bmod 5$ | $n \bmod 7$ | $n \bmod 11$ | $n \bmod 15$ |
     | --: | ----------: | ----------: | ----------: | ----------: | ----------: | -----------: | -----------: |
     | `27` | `2081` | `2083` | `0` | `2` | `6` | `5` | `12` |
     | `30` | `2087` | `2089` | `0` | `0` | `2` | `8` | `0` |
     | `42` | `2111` | `2113` | `0` | `2` | `0` | `9` | `12` |
     | `51` | `2129` | `2131` | `0` | `1` | `2` | `7` | `6` |
     | `57` | `2141` | `2143` | `0` | `2` | `1` | `2` | `12` |
     | `105` | `2237` | `2239` | `0` | `0` | `0` | `6` | `0` |
     | `120` | `2267` | `2269` | `0` | `0` | `1` | `10` | `0` |
     | `141` | `2309` | `2311` | `0` | `1` | `1` | `9` | `6` |
     | `156` | `2339` | `2341` | `0` | `1` | `2` | `2` | `6` |
     | `177` | `2381` | `2383` | `0` | `2` | `2` | `1` | `12` |

   - `least_positive_solution : ∀ {n}, IsSolution n → 27 ≤ n` — proves `(2081, 2083)` (`n = 27`, 54 years after 2027) is the **exact next** twin-prime year pair.

3. **Modular Sieve Obstructions**
   - `not_dvd_of_solution`: no prime $q \le 2027$ divides $2027 + 2n$ or $2029 + 2n$.
   - `three_dvd_of_solution`: every positive solution satisfies $3 \mid n$, i.e. steps in multiples of $6$ (`exists_step_six_of_solution`: `(2027 + 6k, 2029 + 6k)`).
   - `mod_five_of_solution`: $n \bmod 5 \notin \{3, 4\}$.
   - `mod_seven_of_solution`: $n \bmod 7 \notin \{4, 5\}$.
   - `mod_eleven_of_solution`: $n \bmod 11 \notin \{3, 4\}$.
   - `mod_fifteen_of_solution`: $n \bmod 15 \in \{0, 6, 12\}$.
   - `mod_thirty_twin_of_solution`: $(2027 + 2n) \bmod 30 \in \{11, 17, 29\}$ (the three admissible twin-prime classes modulo $30$).

4. **Exact Equivalence with the Twin Prime Conjecture**
   - `oddBase_iff_twinPrimeConjecture`: for **any** odd natural number $a$ (prime or composite!), the existence of infinitely many $n > 0$ with $a + 2n$ and $a + 2 + 2n$ prime is strictly equivalent to `TwinPrimeConjecture`. The premise *"given that 2027 and 2029 are prime"* makes $n = 0$ a twin prime pair, while leaving the $n > 0$ infinitude problem completely unchanged.
   - `newYear2027_iff_twinPrimeConjecture : NewYear2027Problem ↔ TwinPrimeConjecture`.
   - `solutionSet_infinite_iff_twinPrimeSet_infinite : SolutionSet.Infinite ↔ TwinPrimeSet.Infinite` (Mathlib `Set.Infinite` equivalence).

5. **Bounded Prime Gaps & the Polymath8b (`246 → 2`) Bridge**
   - `exactPrimeGap_two_iff_newYear2027 : ExactPrimeGap 2 ↔ NewYear2027Problem`.
   - `boundedPrimeGap_two_iff_newYear2027 : BoundedPrimeGap 2 ↔ NewYear2027Problem`.
   - `not_boundedPrimeGap_one : ¬ BoundedPrimeGap 1` ($H = 2$ is sharp and cannot be lowered).
   - `boundedPrimeGap_iff_exists_even_exactPrimeGap`: `BoundedPrimeGap H` holds iff at least one positive **even** gap $k \le H$ occurs infinitely often.
   - `polymath8b_iff_exists_even_gap_le_246`: instantiates the pigeonhole bridge at Polymath8b's unconditional bound $H = 246$.
   - `newYear2027_implies_boundedPrimeGap_246` and `newYear2027_implies_boundedPrimeGap_6`.

## The Single Isolated Open Barrier (`NewYear2027/OpenProblem.lean`)

- **Known unconditionally** (Zhang 2013; Maynard 2013; Polymath8b 2014): `BoundedPrimeGap 246` — some positive even gap $k \in \{2, 4, \dots, 246\}$ occurs infinitely often.
- **Known conditionally** under the generalized Elliott–Halberstam conjecture (Polymath8b 2014): `BoundedPrimeGap 6`.
- **Open (Twin Prime Conjecture):** sharpening $H = 246$ (or $H = 6$) all the way down to $H = 2$ (`ExactPrimeGap 2`).

[`NewYear2027/OpenProblem.lean`](NewYear2027/OpenProblem.lean) isolates this **single** open step as an explicit, honest `sorry` (`twinPrimeConjecture_open`), and derives `newYear2027_open : NewYear2027Problem` from it via `newYear2027_iff_twinPrimeConjecture`.

## Build & Verify

Toolchain: Lean `4.24.0` + Mathlib `v4.24.0` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

```sh
# Download prebuilt Mathlib oleans (recommended)
lake exe cache get

# Build the verified zero-sorry library
lake build

# Verify every theorem in NewYear2027.TwinPrime2027 uses only standard axioms (no sorryAx)
lake env lean Audit.lean

# Separately typecheck the isolated open-problem reduction (1 explicit intentional sorry)
lake build NewYear2027.OpenProblem
```
