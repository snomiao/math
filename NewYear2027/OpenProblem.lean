import NewYear2027.TwinPrime2027

/-!
# Isolated Open Problem Barrier: Twin Prime Conjecture (`H = 246 → 2`)

Everything provable about the 2027 New Year math puzzle is machine-verified with **zero `sorry`**
in `NewYear2027/TwinPrime2027.lean`.

This module isolates the **single** open mathematical barrier:

- **Known unconditionally (Zhang 2013; Maynard 2013; Polymath8b 2014):** `BoundedPrimeGap 246`
  (some positive even gap `k ≤ 246` occurs infinitely often).
- **Known under the generalized Elliott–Halberstam conjecture (Polymath8b 2014):**
  `BoundedPrimeGap 6`.
- **Open (Twin Prime Conjecture):** sharpening `H = 246` (or `H = 6`) down to `H = 2`,
  i.e., `ExactPrimeGap 2` / `TwinPrimeConjecture`.

Per `NewYear2027.newYear2027_iff_twinPrimeConjecture`, the 2027 New Year puzzle reduces
strictly and without loss to this single famous open conjecture.
-/

namespace NewYear2027.OpenProblem

/-- **Open Conjecture (Twin Prime Conjecture):** there exist infinitely many primes `p` such that
`p + 2` is also prime. Left as an honest, isolated `sorry`. -/
theorem twinPrimeConjecture_open : TwinPrimeConjecture := by
  sorry

/-- Exact reduction of the 2027 New Year Problem to the Twin Prime Conjecture. -/
theorem newYear2027_open : NewYear2027Problem :=
  newYear2027_iff_twinPrimeConjecture.mpr twinPrimeConjecture_open

/-- Set-theoretic (`Set.Infinite`) form of the reduction. -/
theorem newYear2027_open_infinite : SolutionSet.Infinite :=
  newYear2027Problem_iff_infinite.mp newYear2027_open

end NewYear2027.OpenProblem
