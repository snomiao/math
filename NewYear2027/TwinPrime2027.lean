import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.NormNum.Prime

/-!
# The 2027 New Year Twin Prime Problem

Problem statement:
> Given that `2027` and `2029` are both prime, prove that there exist infinitely many
> positive integers `n` such that `2027 + 2n` and `2029 + 2n` are both prime.

This file contains **only** 100% machine-verified theorems (zero `sorry`, zero custom axioms):

1. Verification that `(2027, 2029)` is indeed a twin prime pair.
2. Concrete positive witnesses (`n = 27, 30, 42, 51, 57, 105, 120, 141, 156, 177`) and a proof
   that `n = 27` (yielding `(2081, 2083)`) is the **exact least** positive solution.
3. Modular sieve obstructions for every positive solution (`3 ∣ n`, `mod 5`, `mod 7`, `mod 11`,
   combined `mod 15`, twin-prime classification `mod 30`, and a general prime-sieve lemma for
   every prime `q ≤ 2027`).
4. Exact equivalence between the 2027 New Year Problem (and indeed the same statement for **any**
   odd starting year `a`) and the Twin Prime Conjecture — both in `∀ N, ∃ n ≥ N, ...` form and in
   Mathlib's `Set.Infinite` form.
5. Structural bridge to Bounded Prime Gaps (Zhang / Maynard / Polymath8b):
   - `ExactPrimeGap 2 ↔ BoundedPrimeGap 2 ↔ TwinPrimeConjecture ↔ NewYear2027Problem`
   - `¬ BoundedPrimeGap 1` (sharp minimality of gap `2`)
   - `BoundedPrimeGap H ↔ ∃ k, 0 < k ∧ k ≤ H ∧ Even k ∧ ExactPrimeGap k`
   - `NewYear2027Problem → BoundedPrimeGap 246` and `NewYear2027Problem → BoundedPrimeGap 6`

The single open barrier (`TwinPrimeConjecture` / reducing Polymath8b's `H = 246` to `H = 2`)
is isolated separately in `NewYear2027/OpenProblem.lean`.
-/

namespace NewYear2027

/-! ## 1. The Given Premise: `(2027, 2029)` is a Twin Prime Pair -/

theorem prime_2027 : Nat.Prime 2027 := by norm_num

theorem prime_2029 : Nat.Prime 2029 := by norm_num

theorem twin_prime_2027_2029 : Nat.Prime 2027 ∧ Nat.Prime 2029 :=
  ⟨prime_2027, prime_2029⟩

/-! ## 2. Problem Formulation & Concrete Witnesses -/

/-- A positive integer `n` is a solution to the 2027 New Year puzzle if `2027 + 2n` and
`2029 + 2n` are both prime. -/
def IsSolution (n : ℕ) : Prop :=
  0 < n ∧ Nat.Prime (2027 + 2 * n) ∧ Nat.Prime (2029 + 2 * n)

/-- The set of all positive solutions to the 2027 New Year puzzle. -/
def SolutionSet : Set ℕ :=
  {n : ℕ | IsSolution n}

/-- The 2027 New Year Problem: there exist arbitrarily large positive solutions `n`. -/
def NewYear2027Problem : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsSolution n

/-- Elementary characterization of infinite subsets of `ℕ` via unboundedness. -/
theorem setInfinite_iff_forall_exists_ge (S : Set ℕ) :
    S.Infinite ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ∈ S := by
  constructor
  · intro hS N
    by_contra h
    push_neg at h
    have hsub : S ⊆ ↑(Finset.range N) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_of_not_ge fun hge => h n hge hn
    exact hS ((Finset.range N).finite_toSet.subset hsub)
  · intro h hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨n, hnge, hnS⟩ := h (M + 1)
    have hnle : n ≤ M := hM hnS
    omega

theorem newYear2027Problem_iff_infinite : NewYear2027Problem ↔ SolutionSet.Infinite :=
  (setInfinite_iff_forall_exists_ge SolutionSet).symm

/-- First 10 positive solutions `(n, 2027 + 2n, 2029 + 2n)`:
- `n = 27`  → `(2081, 2083)`
- `n = 30`  → `(2087, 2089)`
- `n = 42`  → `(2111, 2113)`
- `n = 51`  → `(2129, 2131)`
- `n = 57`  → `(2141, 2143)`
- `n = 105` → `(2237, 2239)`
- `n = 120` → `(2267, 2269)`
- `n = 141` → `(2309, 2311)`
- `n = 156` → `(2339, 2341)`
- `n = 177` → `(2381, 2383)`
-/
theorem solution_27 : IsSolution 27 := by unfold IsSolution; norm_num
theorem solution_30 : IsSolution 30 := by unfold IsSolution; norm_num
theorem solution_42 : IsSolution 42 := by unfold IsSolution; norm_num
theorem solution_51 : IsSolution 51 := by unfold IsSolution; norm_num
theorem solution_57 : IsSolution 57 := by unfold IsSolution; norm_num
theorem solution_105 : IsSolution 105 := by unfold IsSolution; norm_num
theorem solution_120 : IsSolution 120 := by unfold IsSolution; norm_num
theorem solution_141 : IsSolution 141 := by unfold IsSolution; norm_num
theorem solution_156 : IsSolution 156 := by unfold IsSolution; norm_num
theorem solution_177 : IsSolution 177 := by unfold IsSolution; norm_num

/-! ## 3. Modular Sieve Obstructions -/

/-- No prime `q ≤ 2027` can divide either `2027 + 2n` or `2029 + 2n` when `n` is a positive
solution, because both numbers strictly exceed `2027`. -/
theorem not_dvd_of_solution {n q : ℕ} (hn : IsSolution n) (hq : Nat.Prime q) (hle : q ≤ 2027) :
    ¬ q ∣ 2027 + 2 * n ∧ ¬ q ∣ 2029 + 2 * n := by
  rcases hn with ⟨hpos, hp1, hp2⟩
  constructor
  · intro hdvd
    rcases hp1.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq.ne_one h1
    · omega
  · intro hdvd
    rcases hp2.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq.ne_one h1
    · omega

/-- Every positive solution `n` must be a multiple of `3` (since `2027 ≡ 2` and `2029 ≡ 1 (mod 3)`). -/
theorem three_dvd_of_solution {n : ℕ} (hn : IsSolution n) : 3 ∣ n := by
  have ⟨hnd1, hnd2⟩ := not_dvd_of_solution hn (by norm_num : Nat.Prime 3) (by omega)
  have h1 : (2027 + 2 * n) % 3 ≠ 0 := fun h => hnd1 (Nat.dvd_of_mod_eq_zero h)
  have h2 : (2029 + 2 * n) % 3 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
  have hne1 : n % 3 ≠ 1 := by omega
  have hne2 : n % 3 ≠ 2 := by omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Equivalently, every positive solution has the form `(2027 + 6k, 2029 + 6k)` for `k > 0`. -/
theorem exists_step_six_of_solution {n : ℕ} (hn : IsSolution n) :
    ∃ k : ℕ, 0 < k ∧ n = 3 * k ∧ Nat.Prime (2027 + 6 * k) ∧ Nat.Prime (2029 + 6 * k) := by
  obtain ⟨k, rfl⟩ := three_dvd_of_solution hn
  rcases hn with ⟨hpos, hp1, hp2⟩
  refine ⟨k, by omega, rfl, ?_, ?_⟩
  · rwa [show 2027 + 6 * k = 2027 + 2 * (3 * k) by omega]
  · rwa [show 2029 + 6 * k = 2029 + 2 * (3 * k) by omega]

/-- Modulo `5`, a positive solution cannot satisfy `n ≡ 3` or `n ≡ 4 (mod 5)`. -/
theorem mod_five_of_solution {n : ℕ} (hn : IsSolution n) : n % 5 ≠ 3 ∧ n % 5 ≠ 4 := by
  have ⟨hnd1, hnd2⟩ := not_dvd_of_solution hn (by norm_num : Nat.Prime 5) (by omega)
  have h1 : (2027 + 2 * n) % 5 ≠ 0 := fun h => hnd1 (Nat.dvd_of_mod_eq_zero h)
  have h2 : (2029 + 2 * n) % 5 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Modulo `7`, a positive solution cannot satisfy `n ≡ 4` or `n ≡ 5 (mod 7)`. -/
theorem mod_seven_of_solution {n : ℕ} (hn : IsSolution n) : n % 7 ≠ 4 ∧ n % 7 ≠ 5 := by
  have ⟨hnd1, hnd2⟩ := not_dvd_of_solution hn (by norm_num : Nat.Prime 7) (by omega)
  have h1 : (2027 + 2 * n) % 7 ≠ 0 := fun h => hnd1 (Nat.dvd_of_mod_eq_zero h)
  have h2 : (2029 + 2 * n) % 7 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Modulo `11`, a positive solution cannot satisfy `n ≡ 3` or `n ≡ 4 (mod 11)`. -/
theorem mod_eleven_of_solution {n : ℕ} (hn : IsSolution n) : n % 11 ≠ 3 ∧ n % 11 ≠ 4 := by
  have ⟨hnd1, hnd2⟩ := not_dvd_of_solution hn (by norm_num : Nat.Prime 11) (by omega)
  have h1 : (2027 + 2 * n) % 11 ≠ 0 := fun h => hnd1 (Nat.dvd_of_mod_eq_zero h)
  have h2 : (2029 + 2 * n) % 11 ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Combining the `mod 3` and `mod 5` obstructions forces `n % 15 ∈ {0, 6, 12}`. -/
theorem mod_fifteen_of_solution {n : ℕ} (hn : IsSolution n) :
    n % 15 = 0 ∨ n % 15 = 6 ∨ n % 15 = 12 := by
  have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (three_dvd_of_solution hn)
  have ⟨h5a, h5b⟩ := mod_five_of_solution hn
  omega

/-- Equivalently, the resulting twin prime `2027 + 2n` must lie in one of the three admissible
residue classes `11, 17, 29 (mod 30)`. -/
theorem mod_thirty_twin_of_solution {n : ℕ} (hn : IsSolution n) :
    (2027 + 2 * n) % 30 = 11 ∨ (2027 + 2 * n) % 30 = 17 ∨ (2027 + 2 * n) % 30 = 29 := by
  rcases mod_fifteen_of_solution hn with h | h | h <;> omega

/-- `n = 27` (giving `(2081, 2083)`) is the **exact least** positive solution to the 2027 puzzle:
there are no twin-prime year pairs between `(2027, 2029)` and `(2081, 2083)`. -/
theorem least_positive_solution {n : ℕ} (hn : IsSolution n) : 27 ≤ n := by
  by_contra hlt
  have hpos : 0 < n := hn.1
  have h15 := mod_fifteen_of_solution hn
  have h7 := mod_seven_of_solution hn
  have h11 := mod_eleven_of_solution hn
  have hcases : n = 6 ∨ n = 21 := by omega
  rcases hcases with rfl | rfl
  · have h2041 : ¬ Nat.Prime (2029 + 2 * 6) := by norm_num
    exact h2041 hn.2.2
  · have h2071 : ¬ Nat.Prime (2029 + 2 * 21) := by norm_num
    exact h2071 hn.2.2

/-! ## 4. Exact Equivalence with the Twin Prime Conjecture -/

/-- The Twin Prime Conjecture: there exist arbitrarily large primes `p` such that `p + 2` is also
prime. -/
def TwinPrimeConjecture : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)

/-- The set of lower members of twin prime pairs. -/
def TwinPrimeSet : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}

theorem twinPrimeConjecture_iff_infinite : TwinPrimeConjecture ↔ TwinPrimeSet.Infinite :=
  (setInfinite_iff_forall_exists_ge TwinPrimeSet).symm

/-- General odd-base equivalence: for **any** odd natural number `a` (whether `a` and `a + 2` are
prime or not!), the existence of infinitely many `n > 0` with `a + 2n` and `a + 2 + 2n` prime is
equivalent to the Twin Prime Conjecture.

Thus, the festive hypothesis "given that `2027` and `2029` are prime" makes `n = 0` a valid pair
but is mathematically unnecessary for the infinitude statement. -/
theorem oddBase_iff_twinPrimeConjecture (a : ℕ) (ha : Odd a) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Nat.Prime (a + 2 * n) ∧ Nat.Prime (a + 2 + 2 * n)) ↔
      TwinPrimeConjecture := by
  rcases ha with ⟨m, rfl⟩
  constructor
  · intro h N
    obtain ⟨n, hN, _, hp1, hp2⟩ := h N
    refine ⟨2 * m + 1 + 2 * n, by omega, hp1, ?_⟩
    have heq : 2 * m + 1 + 2 * n + 2 = 2 * m + 1 + 2 + 2 * n := by omega
    rw [heq]
    exact hp2
  · intro h N
    obtain ⟨p, hpge, hp1, hp2⟩ := h (max 3 (2 * m + 1 + 2 * (N + 1)))
    have hp_odd : Odd p := hp1.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨r, rfl⟩
    refine ⟨r - m, by omega, by omega, ?_, ?_⟩
    · have heq : 2 * m + 1 + 2 * (r - m) = 2 * r + 1 := by omega
      rw [heq]
      exact hp1
    · have heq : 2 * m + 1 + 2 + 2 * (r - m) = 2 * r + 1 + 2 := by omega
      rw [heq]
      exact hp2

/-- **Main Equivalence Theorem**: the 2027 New Year Problem is strictly equivalent to the
Twin Prime Conjecture. -/
theorem newYear2027_iff_twinPrimeConjecture : NewYear2027Problem ↔ TwinPrimeConjecture := by
  have hodd : Odd (2027 : ℕ) := ⟨1013, by norm_num⟩
  simpa [NewYear2027Problem, IsSolution] using oddBase_iff_twinPrimeConjecture 2027 hodd

/-- Set-theoretic formulation of the exact equivalence via `Set.Infinite`. -/
theorem solutionSet_infinite_iff_twinPrimeSet_infinite :
    SolutionSet.Infinite ↔ TwinPrimeSet.Infinite :=
  newYear2027Problem_iff_infinite.symm.trans
    (newYear2027_iff_twinPrimeConjecture.trans twinPrimeConjecture_iff_infinite)

/-! ## 5. Bounded Prime Gaps & the Polymath8b (`246 → 2`) Bridge -/

/-- Infinitely many prime pairs separated by an **exact** gap `k`. -/
def ExactPrimeGap (k : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + k)

/-- Infinitely many pairs of distinct primes `(p, q)` with `0 < q - p ≤ H`. -/
def BoundedPrimeGap (H : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q ≤ p + H

theorem exactPrimeGap_two_iff_twinPrimeConjecture : ExactPrimeGap 2 ↔ TwinPrimeConjecture :=
  Iff.rfl

theorem exactPrimeGap_two_iff_newYear2027 : ExactPrimeGap 2 ↔ NewYear2027Problem :=
  newYear2027_iff_twinPrimeConjecture.symm

theorem boundedPrimeGap_mono {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) :
    BoundedPrimeGap H₁ → BoundedPrimeGap H₂ := by
  intro h1 N
  obtain ⟨p, q, hpN, hpp, hqp, hlt, hle⟩ := h1 N
  exact ⟨p, q, hpN, hpp, hqp, hlt, le_trans hle (Nat.add_le_add_left h p)⟩

/-- `H = 2` is the sharp lower threshold: no gap bound `H ≤ 1` can hold infinitely often,
because every prime `p ≥ 3` is odd so `p + 1` is even and composite. -/
theorem not_boundedPrimeGap_one : ¬ BoundedPrimeGap 1 := by
  intro h
  obtain ⟨p, q, hp3, hpp, hqp, hlt, hle⟩ := h 3
  have hqeq : q = p + 1 := by omega
  subst hqeq
  have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
  have hq_odd : Odd (p + 1) := hqp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨a, ha⟩
  rcases hq_odd with ⟨b, hb⟩
  omega

/-- A bounded prime gap of `H = 2` is equivalent to the Twin Prime Conjecture. -/
theorem boundedPrimeGap_two_iff_twinPrimeConjecture : BoundedPrimeGap 2 ↔ TwinPrimeConjecture := by
  constructor
  · intro h N
    obtain ⟨p, q, hpge, hpp, hqp, hlt, hle⟩ := h (max N 3)
    have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hqp.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    have hqeq : q = p + 2 := by omega
    subst hqeq
    exact ⟨p, le_trans (le_max_left N 3) hpge, hpp, hqp⟩
  · intro h N
    obtain ⟨p, hpN, hpp, hqp⟩ := h N
    exact ⟨p, p + 2, hpN, hpp, hqp, by omega, le_rfl⟩

theorem boundedPrimeGap_two_iff_newYear2027 : BoundedPrimeGap 2 ↔ NewYear2027Problem :=
  boundedPrimeGap_two_iff_twinPrimeConjecture.trans newYear2027_iff_twinPrimeConjecture.symm

/-- **Pigeonhole Bridge**: `BoundedPrimeGap H` holds if and only if there is at least one
positive **even** gap `k ≤ H` occurring infinitely often. -/
theorem boundedPrimeGap_iff_exists_even_exactPrimeGap (H : ℕ) :
    BoundedPrimeGap H ↔ ∃ k : ℕ, 0 < k ∧ k ≤ H ∧ Even k ∧ ExactPrimeGap k := by
  constructor
  · induction H with
    | zero =>
      intro h
      obtain ⟨p, q, _, _, _, hlt, hle⟩ := h 0
      omega
    | succ H ih =>
      intro h
      by_cases hH : ExactPrimeGap (H + 1)
      · refine ⟨H + 1, Nat.succ_pos H, le_rfl, ?_, hH⟩
        obtain ⟨p, hp3, hpp, hqp⟩ := hH 3
        have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
        have hq_odd : Odd (p + (H + 1)) := hqp.odd_of_ne_two (by omega)
        rcases hp_odd with ⟨a, ha⟩
        rcases hq_odd with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      · simp only [ExactPrimeGap, not_forall, not_exists, not_and] at hH
        obtain ⟨M, hM⟩ := hH
        have hprev : BoundedPrimeGap H := by
          intro N
          obtain ⟨p, q, hpge, hpp, hqp, hlt, hle⟩ := h (max N M)
          refine ⟨p, q, le_trans (le_max_left N M) hpge, hpp, hqp, hlt, ?_⟩
          by_contra hgt
          have hqeq : q = p + (H + 1) := by omega
          subst hqeq
          exact hM p (le_trans (le_max_right N M) hpge) hpp hqp
        obtain ⟨k, hkpos, hkle, hkeven, hk⟩ := ih hprev
        exact ⟨k, hkpos, Nat.le_succ_of_le hkle, hkeven, hk⟩
  · rintro ⟨k, hkpos, hkle, _, hk⟩ N
    obtain ⟨p, hpN, hpp, hqp⟩ := hk N
    exact ⟨p, p + k, hpN, hpp, hqp, by omega, Nat.add_le_add_left hkle p⟩

/-- Polymath8b (2014) proves `BoundedPrimeGap 246` unconditionally, which by the Pigeonhole Bridge
guarantees that *some* positive even gap `k ∈ {2, 4, …, 246}` occurs infinitely often. -/
theorem polymath8b_iff_exists_even_gap_le_246 :
    BoundedPrimeGap 246 ↔ ∃ k : ℕ, 0 < k ∧ k ≤ 246 ∧ Even k ∧ ExactPrimeGap k :=
  boundedPrimeGap_iff_exists_even_exactPrimeGap 246

/-- The 2027 New Year Problem implies Polymath8b's `H = 246` bound (and requires sharpening
`H = 246` all the way down to `H = 2`). -/
theorem newYear2027_implies_boundedPrimeGap_246 : NewYear2027Problem → BoundedPrimeGap 246 :=
  fun h => boundedPrimeGap_mono (by omega : 2 ≤ 246)
    (boundedPrimeGap_two_iff_newYear2027.mpr h)

/-- Likewise, it implies the conditional Elliott–Halberstam bound `H = 6` (Maynard / Polymath8b). -/
theorem newYear2027_implies_boundedPrimeGap_6 : NewYear2027Problem → BoundedPrimeGap 6 :=
  fun h => boundedPrimeGap_mono (by omega : 2 ≤ 6)
    (boundedPrimeGap_two_iff_newYear2027.mpr h)

end NewYear2027
