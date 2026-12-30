import Spectral.Pruefer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Principal Neumann and periodic gaps at a nonnegative mean.
This file checks the two-peak inequality, aggregation and the
nonlinear estimates after the ground-state transformation. -/
noncomputable section
open Real Finset
namespace Spectral.Peaks

/-- Each side of a zero is normalized by its own peak height. -/
theorem between_peaks {u v R S : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < R) (hs : 0 < S) :
    4/(u*v*(R+S)) ≤ 1/(u^2*R) + 1/(v^2*S) := by
  field_simp
  nlinarith only [sq_nonneg (u*R-v*S),mul_nonneg
    (sq_nonneg (u-v)) (mul_nonneg hr.le hs.le)]

/-- The small-level variation penalty is strict for negative mass. -/
theorem transfer_factor {t N : ℝ} (ht : t ≤ 1) (hn : 0 ≤ N) (hp : N < 1) :
    1 ≤ Real.exp (-t*N)/(1-N) ∧ (0 < N → 1 < Real.exp (-t*N)/(1-N)) := by
  have h : -N ≤ -t*N := by nlinarith
  have cmp := Real.exp_le_exp.mpr h
  rw [le_div_iff₀ (sub_pos.mpr hp),one_mul]
  constructor
  · linarith only [cmp,Real.add_one_le_exp (-N)]
  · intro e
    rw [lt_div_iff₀ (sub_pos.mpr hp),one_mul]
    linarith only [cmp,Real.add_one_lt_exp (neg_ne_zero.mpr e.ne')]

private def poly (x : ℝ) := 1+x^2/6+x^4/120+x^6/5040

private lemma poly_pos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 4/3) :
    1+x/2 < (2-x/3-x^2/6)*poly x := by
  have hpow (n : ℕ) : x^n ≤ (4/3:ℝ)^n := pow_le_pow_left₀ hx h n
  unfold poly
  linarith only [h,sq_nonneg (x-4/3),hpow 3,hpow 4,hpow 5,hpow 6,hpow 7,hpow 8]

private lemma poly_le {x : ℝ} (hx : 0 ≤ x) : x*poly x ≤ sinh x := by
  have ht := Real.hasSum_sinh x
  have h := ht.summable.sum_le_tsum (range 4) (fun n _ => by positivity)
  rw [ht.tsum_eq] at h
  unfold poly
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem scalar_cut {x : ℝ} (hx : 0 < x) (hu : x ≤ 4/3) :
    x/sinh x < 2/(1+x/2)-x/3 := by
  have hs := Real.sinh_pos_iff.mpr hx
  have h := poly_pos hx.le hu
  have hn : 0 < 2-x/3-x^2/6 := by
    nlinarith only [hu,pow_le_pow_left₀ hx.le hu 2]
  rw [div_lt_iff₀ hs]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+x/2 by positivity)
  calc
    _ < x*((2-x/3-x^2/6)*poly x) := by rw [mul_comm]; exact mul_lt_mul_of_pos_left h hx
    _ = (2-x/3-x^2/6)*(x*poly x) := by ring
    _ ≤ (2-x/3-x^2/6)*sinh x := mul_le_mul_of_nonneg_left (poly_le hx.le) hn.le
    _ = _ := by field_simp; ring

/-- A completed square trades the upper bound on the mean for a
lower bound on the sum of inverse transfers. -/
theorem large_level {x t s : ℝ} (hx : 0 < x) (hu : x ≤ 4/3)
    (hs : 0 ≤ s) (h : t^2+2*x*s ≤ x^2) :
    x/sinh x < 2*(1-t/√12)^2/(1+s) := by
  let A := 1+x/2
  have hA : 0 < A := by unfold A; positivity
  have hh : 1+s ≤ A-t^2/(2*x) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < 2*x)]
    unfold A
    linarith only [h]
  have e : (1-t/√12)^2-(1/A-x/6)*(A-t^2/(2*x)) =
      (t-2*x*A/√12)^2/(2*x*A) := by
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    ring
  have hc := scalar_cut hx hu
  have hA₂ : 2/A-x/3 = 2*(1/A-x/6) := by ring
  change x/sinh x < 2/A-x/3 at hc
  rw [hA₂] at hc
  have hp : 0 < 1/A-x/6 := by
    exact pos_of_mul_pos_right ((div_pos hx (Real.sinh_pos_iff.mpr hx)).trans hc)
      (by norm_num : (0:ℝ) ≤ 2)
  refine hc.trans_le ?_
  rw [le_div_iff₀ (show 0 < 1+s by positivity)]
  have aux := mul_le_mul_of_nonneg_left hh hp.le
  have hsq := div_nonneg (sq_nonneg (t-2*x*A/√12)) (show 0 ≤ 2*x*A by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (aux.trans (sub_nonneg.mp (e.symm ▸ hsq))) (by norm_num)

/-- Cauchy--Schwarz over all bridge lengths. E i is the square root
of interval length times the local logarithmic derivative energy. -/
theorem assemble {q : ℕ} (ℓ T E : Fin q → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hT : ∀ i, 0 ≤ T i) (h : ∑ i, ℓ i ≤ 1)
    (local_bound : ∀ i, 1-E i/√12 ≤ √(ℓ i) * √(T i)) :
    q - (∑ i, E i)/√12 ≤ √(∑ i, T i) := by
  have h₁ := Finset.sum_le_sum (s := univ) (fun i _ => local_bound i)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const] at h₁
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h₁
  refine h₁.trans ((Real.sum_sqrt_mul_sqrt_le univ hℓ hT).trans ?_)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (by simpa using Real.sqrt_le_sqrt h)


/-- The negative mass estimate in terms of the relative excess. -/
theorem mass_estimate {t N ε : ℝ} (h : t ≤ 4/5) (hn : 0 ≤ N) (hp : N < 1)
    (hε : Real.exp (-t*N)/(1-N) ≤ 1+ε) : N ≤ 5*ε := by
  have he := (div_le_iff₀ (sub_pos.mpr hp)).mp hε
  have h₁ : 0 ≤ ε := by
    linarith only [hε,(transfer_factor (by linarith : t ≤ 1) hn hp).1]
  linarith only [Real.add_one_le_exp (-t*N),he,mul_le_mul_of_nonneg_right h hn,
    mul_nonneg h₁ hn]

/-- Combine the energy estimate with the peak sum. Here x = a/q
and t is the norm of the logarithmic derivative divided by q. -/
theorem gap_large {q : ℕ} {x t s Δ : ℝ} (hq : 0 < (q:ℝ))
    (hx : 0 < x) (hu : x ≤ 4/3) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : t^2+2*x*s ≤ x^2)
    (ℓ T E : Fin q → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hT : ∀ i, 0 ≤ T i)
    (hlen : ∑ i, ℓ i ≤ 1) (hE : ∑ i, E i ≤ q*t)
    (local_bound : ∀ i, 1-E i/√12 ≤ √(ℓ i) * √(T i))
    (bridge : 4*∑ i, T i ≤ Δ*((1+s)/2)) :
    4*(q:ℝ)^2*(x/sinh x) < Δ := by
  have hxs : 0 ≤ 2*x*s := by positivity
  have htx := (sq_le_sq₀ ht hx.le).mp (by linarith only [h,hxs])
  have htq : t ≤ √12 := by
    refine (htx.trans hu).trans (Real.le_sqrt_of_sq_le ?_)
    norm_num
  have hp := sub_nonneg.mpr ((div_le_one (by positivity : 0 < √12)).mpr htq)
  have hlocal : (q:ℝ)*(1-t/√12) ≤ √(∑ i, T i) := by
    refine le_trans ?_ (assemble ℓ T E hℓ hT hlen local_bound)
    rw [mul_sub,mul_one,← mul_div_assoc]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hE (by positivity)) _
  have hsq := (sq_le_sq₀ (mul_nonneg hq.le hp) (Real.sqrt_nonneg _)).mpr hlocal
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hT i)), mul_pow] at hsq
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (large_level hx hu hs h)
    (show 0 < 4*(q:ℝ)^2 by positivity)) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+s)]
  linarith only [hsq,bridge]

theorem gap_small {t N Δ x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (ht : t ≤ 1) (hn : 0 ≤ N) (hp : N < 1)
    (bridge : 4*q^2*(x/sinh x) * (Real.exp (-t*N)/(1-N)) ≤ Δ) :
    4*q^2*(x/sinh x) ≤ Δ ∧ (4*q^2*(x/sinh x) = Δ → N = 0) := by
  have h : 0 < 4*q^2*(x/sinh x) :=
    mul_pos (by positivity) (div_pos hx (Real.sinh_pos_iff.mpr hx))
  obtain ⟨h₁,h₂⟩ := transfer_factor ht hn hp
  constructor
  · exact le_trans (le_mul_of_one_le_right h.le h₁) bridge
  · intro eq
    by_contra hN
    have hlt := (lt_mul_of_one_lt_right h (h₂ (hn.lt_of_ne (Ne.symm hN)))).trans_le bridge
    exact hlt.ne eq

/-- The extreme vectors in a regular chain or even cycle are
constant and alternating. -/
theorem cell_energy {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    (u^2+v^2) * ((cosh x-1)/sinh x) ≤
      ((u^2+v^2)*cosh x-2*u*v)/sinh x ∧
    ((u^2+v^2)*cosh x-2*u*v)/sinh x ≤ (u^2+v^2) * ((cosh x+1)/sinh x) := by
  rw [← mul_div_assoc,← mul_div_assoc]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (u-v)])
      (Real.sinh_pos_iff.mpr hx).le
  · exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (u+v)])
      (Real.sinh_pos_iff.mpr hx).le

end Spectral.Peaks
