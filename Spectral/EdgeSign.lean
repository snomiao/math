import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed multipliers at a change of sign of a minimizing
two-edge density. A Volterra comparison rules out a nonnegative
departure from flat initial data in a short interval. -/

noncomputable section
open MeasureTheory Set
namespace Spectral.EdgeSign

theorem both_positive {k l u v : ℝ} (ha : 0 < k ∨ 0 < l)
    (hu : 0 < u) (hv : 0 < v) (he : k*u-l*v = 0) :
    0 < k ∧ 0 < l := by
  rcases ha with h|h
  · exact ⟨h, pos_of_mul_pos_left
      (show 0 < l*v by linarith only [he,mul_pos h hu]) hv.le⟩
  · exact ⟨pos_of_mul_pos_left
      (show 0 < k*u by linarith only [he,mul_pos h hv]) hu.le,h⟩

theorem short_kernel {x t h v k b : ℝ}
    (ht : 0 ≤ t) (hx : t ≤ x) (hk : 0 ≤ k)
    (hp : b ≤ h) (hd : -k ≤ v) (hl : x*k ≤ b) :
    0 ≤ h+(x-t)*v := by
  linarith only [hp,hl,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hx),
    mul_nonneg ht hk]

theorem volterra {f g : ℝ → ℝ} {a L x : ℝ}
    (cf : Continuous f)
    (hl : 2*a^2*L^2 < 1) (hx : x ∈ Icc 0 L)
    (hp : 0 ≤ f x) (hm : ∀ t ∈ Icc 0 L, f t ≤ f x)
    (hs : ∀ t ∈ Icc 0 x, 0 ≤ g t)
    (he : f x = 4*a^2*(∫ t in (0:ℝ)..x, (x-t)*f t) -
      2*(∫ t in (0:ℝ)..x, g t)) :
    f x = 0 := by
  have hx0 := hx.1
  have hc : Continuous (fun t => (x-t)*f t) :=
    (continuous_const.sub continuous_id').mul cf
  have cc : Continuous (fun t : ℝ => (x-t)*f x) :=
    (continuous_const.sub continuous_id').mul continuous_const
  have hbound : ∀ t ∈ Icc 0 x, (x-t)*f t ≤ (x-t)*f x := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (hm t ⟨ht.1,ht.2.trans hx.2⟩) (sub_nonneg.mpr ht.2)
  have le := intervalIntegral.integral_mono_on (μ := volume) hx0
    (hc.intervalIntegrable 0 x) (cc.intervalIntegrable 0 x) hbound
  have d : ∀ t ∈ uIcc (0:ℝ) x, HasDerivAt
      (fun t : ℝ => (x*t-t^2/2)*f x) ((x-t)*f x) t := by
    intro t _
    convert (((hasDerivAt_id' t).const_mul x).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).mul_const (f x) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cc.intervalIntegrable 0 x)] at le
  have he' : 0 ≤ ∫ t in (0:ℝ)..x, g t :=
    intervalIntegral.integral_nonneg hx0 hs
  have step : f x ≤ 2*a^2*x^2*f x := by
    linarith only [he,he',mul_le_mul_of_nonneg_left le (sq_nonneg a)]
  have hsmall : 2*a^2*x^2 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx0 hx.2 2) (by positivity)) hl
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _)
    (lt_of_le_of_lt step (mul_lt_of_lt_one_left h hsmall))) hp

end Spectral.EdgeSign
