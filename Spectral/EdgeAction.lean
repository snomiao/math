import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complementary amplitudes and the comparison at opposite
edges. The integrals are over a measure carrying the
signed density w. The two phase energies and Robin terms can be
included in the scalar energies U and V. -/

noncomputable section
open MeasureTheory Set
namespace Spectral.EdgeAction

def fraction (T : ℝ) : ℝ := T/(1+T)

def kinetic (T u : ℝ) : ℝ := T^2*(1-u^2)/(1+T*(1-u^2))

theorem kinetic_identity {T u : ℝ} (hT : 0 < T) (hu : u^2 ≤ 1) :
    T*fraction T - (fraction T)^2*u^2/(1-fraction T*u^2) =
      kinetic T u := by
  have hd : 0 < 1+T*(1-u^2) := by
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hT.le (sub_nonneg.mpr hu))
  unfold fraction kinetic
  rw [show 1-T/(1+T)*u^2 = (1+T*(1-u^2))/(1+T) by field_simp; ring]
  field_simp
  ring

theorem piece {T u v p q a : ℝ} (hT : 0 < T) (hu : u^2 ≤ 1)
    (hv : v^2 = 1-fraction T*u^2) (hd : v*q = -fraction T*u*p) :
    T*fraction T*(p^2+a^2*u^2)-(q^2+a^2*v^2) =
      kinetic T u*p^2+a^2*(T*u^2-1) := by
  have h : 0 < 1-fraction T*u^2 := by
    unfold fraction
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu hT.le]
  have hq : q^2 = (fraction T)^2*u^2/(1-fraction T*u^2)*p^2 := by
    rw [div_mul_eq_mul_div,eq_div_iff h.ne',← hv]
    have e := congrArg (fun b : ℝ => b^2) hd
    linarith only [e]
  have eq : (T+1)*fraction T = T := by unfold fraction; field_simp;ring
  rw [← kinetic_identity hT hu,hq,hv]
  linarith only [congrArg (fun b => b*(a^2*u^2)) eq]

theorem nonnegative {T u : ℝ} (hT : 0 < T) (hu : u^2 ≤ 1) :
    0 ≤ kinetic T u := by
  unfold kinetic
  have hx := sub_nonneg.mpr hu
  positivity

theorem signed_comparison {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {T U V : ℝ} {w u v : D → ℝ}
    (hu : Integrable (fun x => u x^2*w x) μ)
    (hv : Integrable (fun x => v x^2*w x) μ)
    (relation : ∀ x, v x^2 = 1-fraction T*u x^2)
    (first : ∫ x, u x^2*w x ∂μ = T*U)
    (other : -V ≤ ∫ x, v x^2*w x ∂μ) :
    T*fraction T*U-V ≤ ∫ x, w x ∂μ := by
  have h : (∫ x, w x ∂μ) = ∫ x,
      fraction T*(u x^2*w x)+v x^2*w x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [relation]
    ring
  rw [h,integral_add (hu.const_mul _) hv,integral_const_mul,first]
  linarith only [other]

theorem square_completion {v a x y p j : ℝ} (h : v ≠ 0) :
    y^2+a^2*x^2+(-p*(2*x*y)+(p^2-a^2-j^2/v^4)*x^2) =
    v^2*((y-p*x)/v)^2-j^2*x^2/v^4 := by
  field_simp
  ring

theorem upper_trial {T S U V m D : ℝ} (hT : 0 < T)
    (mass : S = fraction T*m+D) (gain : T*fraction T*U-V+(V+D) < S) :
    T*U < m := by
  have hp : 0 < fraction T := by unfold fraction; positivity
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mass,gain]

theorem gap_criterion {T s z b L R : ℝ} (hp : 0 < T)
    (hz : z = b*(1+1/T)) :
    L < b*s ∧ b*s < -T*R ↔ (1+1/T)*L < z*s ∧ z*s < -(1+T)*R := by
  have h : 0 < 1+1/T := by positivity
  have e : (1+1/T)*(-T*R) = -(1+T)*R := by field_simp; ring
  rw [hz,show b*(1+1/T)*s = (1+1/T)*(b*s) by ring,← e,
    mul_lt_mul_iff_right₀ h,mul_lt_mul_iff_right₀ h]

end Spectral.EdgeAction
