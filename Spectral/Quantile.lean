import Spectral.Shape

/-! Optimal one-dimensional quantization for increasing quantiles with
derivative bounds. The length coordinates are local to each step. -/

noncomputable section
open Set MeasureTheory
namespace Spectral.Quantile

variable {m d : ℝ}

theorem moment (m d : ℝ) :
    (∫ t in (0:ℝ)..m, (d*(t-m/2))^2) = d^2*m^3/12 := by
  have c : Continuous (fun t : ℝ => t^2-m*t) := by fun_prop
  have h : (∫ t in 0..m, t^2-m*t+m^2/4) = m^3/12 := by
    rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub ((continuous_id'.pow 2).intervalIntegrable _ _)
        ((continuous_id'.intervalIntegrable _ _).const_mul m),
      intervalIntegral.integral_const_mul,integral_pow,integral_id,
      intervalIntegral.integral_const,smul_eq_mul]
    norm_num
    ring
  rw [mul_div_assoc, ← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem step_lower {Q : ℝ → ℝ} (hc : Continuous Q) (hm : 0 < m) (hd : 0 ≤ d)
    (slope : ∀ x ∈ Ioo 0 m, ∀ y ∈ Ioo 0 m, x ≤ y → d*(y-x) ≤ Q y-Q x)
    (c : ℝ) : d^2*m^3/12 ≤ ∫ t in 0..m, (Q t-c)^2 := by
  let g := fun t => Q t-c-d*(t-m/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hi : MonotoneOn g (Ioo 0 m) := by
    intro x hx y hy hxy
    unfold g
    linarith only [slope x hx y hy hxy]
  have h := Shape.centered hm (hg.intervalIntegrable 0 m) hi
  have h' : 0 ≤ ∫ t in 0..m, 2*d*((t-m/2)*g t) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) h
  have C₁ : Continuous (fun t : ℝ => (d*(t-m/2))^2) := by fun_prop
  have C₂ : Continuous (fun t : ℝ => 2*d*((t-m/2)*g t)) := by fun_prop
  have C₃ : Continuous (fun t : ℝ => (Q t-c)^2) := by fun_prop
  have cmp : (∫ t in 0..m, (d*(t-m/2))^2 + 2*d*((t-m/2)*g t)) ≤
      ∫ t in 0..m, (Q t-c)^2 := by
    apply intervalIntegral.integral_mono_on hm.le
      ((C₁.add C₂).intervalIntegrable _ _)
      (C₃.intervalIntegrable _ _)
    intro x _
    have h0 := sq_nonneg (g x)
    unfold g at *
    linarith only [h0]
  rw [intervalIntegral.integral_add
    (C₁.intervalIntegrable _ _)
    (C₂.intervalIntegrable _ _), moment] at cmp
  linarith only [cmp,h']

theorem step_upper {Q : ℝ → ℝ} (hc : Continuous Q) (hm : 0 < m)
    (slope : ∀ x ∈ Icc 0 m, |Q x-Q (m/2)| ≤ d*|x-m/2|) :
    (∫ t in 0..m, (Q t-Q (m/2))^2) ≤ d^2*m^3/12 := by
  rw [← moment]
  have C₁ : Continuous (fun t : ℝ => (d*(t-m/2))^2) := by fun_prop
  have C₂ : Continuous (fun t : ℝ => (Q t-Q (m/2))^2) := by fun_prop
  apply intervalIntegral.integral_mono_on hm.le
    (C₂.intervalIntegrable _ _) (C₁.intervalIntegrable _ _)
  intro x hx
  have h := pow_le_pow_left₀ (abs_nonneg _) (slope x hx) 2
  simpa only [sq_abs, mul_pow] using h

theorem cube_excess {k : ℕ} (hk : 0 < k)
    (m : Fin k → ℝ) (hs : ∑ i, m i = 1) :
    ∑ i, (m i - 1/k)^2*(m i + 2/k) = ∑ i, (m i)^3 - 1/(k:ℝ)^2 := by
  have h : (0:ℝ) < k := by positivity
  calc
    _ = ∑ i, ((m i)^3 - (3/(k:ℝ)^2)*m i + 2/(k:ℝ)^3) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

theorem quantile_lower {k : ℕ} (hk : 0 < k)
    (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1)
    (Q : Fin k → ℝ → ℝ) (hc : ∀ i, Continuous (Q i)) (hd : 0 ≤ d)
    (slope : ∀ i, ∀ x ∈ Ioo 0 (m i), ∀ y ∈ Ioo 0 (m i), x ≤ y →
      d*(y-x) ≤ Q i y-Q i x) (c : Fin k → ℝ) :
    d^2/(12*(k:ℝ)^2) ≤ ∑ i, ∫ t in 0..m i, (Q i t-c i)^2 := by
  have h : 0 ≤ ∑ i, (m i - 1/k)^2*(m i + 2/k) := by
    apply Finset.sum_nonneg
    intro i _
    have hi := hm i
    positivity
  rw [cube_excess hk m hs, sub_nonneg] at h
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => step_lower (hc i) (hm i) hd (slope i) (c i))
  rw [← Finset.sum_div, ← Finset.mul_sum]
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg d))
    (by norm_num : (0:ℝ) ≤ 12) using 1
  ring

theorem quantile_upper {k : ℕ} (hk : 0 < k)
    (Q : Fin k → ℝ → ℝ) (hc : ∀ i, Continuous (Q i))
    (slope : ∀ i, ∀ t ∈ Icc 0 (1/(k:ℝ)), |Q i t-Q i (1/k/2)| ≤ d*|t-1/k/2|) :
    (∑ i, ∫ t in (0:ℝ)..1/k, (Q i t-Q i (1/k/2))^2) ≤ d^2/(12*(k:ℝ)^2) := by
  have h : (0:ℝ) < k := by positivity
  refine le_trans (Finset.sum_le_sum
    (fun i _ => step_upper (hc i) (by positivity : 0 < 1/(k:ℝ)) (slope i))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  field_simp

theorem loss {α R H ρ : ℝ} (hR : 0 < R) (k : ℕ) :
    ρ*(α*R)*((ρ*(-α*H/R))^2/(12*(k:ℝ)^2)) = α^3*H^2/(12*R)*(ρ^3/(k:ℝ)^2) := by
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow, neg_sq]
  field_simp

end Spectral.Quantile
