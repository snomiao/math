import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The concentration estimate at nearly full mean. The comparison
uses the real Young inequality and an integrated action bound.
The derivative energy can be any upper estimate on the energy
of the modulus provided it is a lower bound for the full energy. -/

noncomputable section
open MeasureTheory
namespace Spectral.EdgeRate

def defect (p q w : ℝ) : ℝ := |w| ^ p / p - w + 1/q

def action (q t : ℝ) : ℝ := (1-|1-2*t^2| ^ q)/q

theorem compare {p q : ℝ} (h : p.HolderConjugate q) (w t : ℝ) :
    2*(-w*t^2) + action q t ≤ defect p q w := by
  have hy := Real.young_inequality w (1-2*t^2) h
  unfold defect action
  rw [sub_div]
  linarith only [hy]

theorem compare_cap {w : ℝ} (hw : |w| ≤ 1) (t : ℝ) :
    2*(-w*t^2) + action 1 t ≤ 1-w := by
  have h := (le_abs_self (w*(1-2*t^2))).trans
    (show |w*(1-2*t^2)| ≤ |1-2*t^2| by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hw)
  simp only [action,Real.rpow_one,div_one]
  linarith only [h]

theorem tilted {p q : ℝ} (h : p.HolderConjugate q) (w t u : ℝ) :
    2*(-w*t^2) ≤ defect p q w - 1/q +
       |1-2*t^2+u| ^ q/q - u*w := by
  have hy := Real.young_inequality w (1-2*t^2+u) h
  unfold defect
  linarith only [hy]

theorem integrated {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {w u d f : D → ℝ} {ε : ℝ}
    (hw : Integrable (fun x => -w x * u x ^ 2) μ)
    (hd : Integrable d μ) (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, 2*(-w x * u x ^ 2) + d x ≤ f x)
    (budget : ∫ x, f x ∂μ ≤ ε) :
    2*(∫ x, -w x * u x ^ 2 ∂μ) + (∫ x, d x ∂μ) ≤ ε := by
  have h' := integral_mono_ae ((hw.const_mul 2).add hd) hf h
  simp only [Pi.add_apply] at h'
  rw [integral_add (hw.const_mul 2) hd,integral_const_mul] at h'
  exact h'.trans budget

/-- Integration of the square with an arbitrary scalar factor,
followed by the choice giving the Cauchy estimate. -/
theorem action_bound {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hm : Integrable (fun x => f x * g x) μ)
    (hp : 0 < ∫ x, f x ^ 2 ∂μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  let A := ∫ x, f x^2 ∂μ
  let M := ∫ x, f x * g x ∂μ
  have h : 0 ≤ ∫ x, M^2*f x^2+A^2*g x^2-(2*M*A)*(f x*g x) ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ M^2*f x^2+A^2*g x^2-(2*M*A)*(f x*g x)
    linarith only [sq_nonneg (M*f x-A*g x)]
  have i1 : Integrable (fun x => M^2*f x^2+A^2*g x^2) μ :=
    (hf.const_mul (M^2)).add (hg.const_mul (A^2))
  rw [integral_sub i1 (hm.const_mul (2*M*A)),
    integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hp
  dsimp [A,M] at h
  linarith only [h]

/-- The bound is valid before passage to the singular limit,
with I the action between the actual minimum and the peak. -/
theorem squeeze {ε A B k I Y : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (hbudget : 2*Y*A+B ≤ ε)
    (hk : 0 < k) (hi : 0 < I) (hpass : (k*I)^2 ≤ A*B) :
    Y ≤ ε^2/(8*k^2*I^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hbudget hb,
    mul_le_mul_of_nonneg_left hpass hy, sq_nonneg (ε-2*B)]

theorem deficit {ε A B k I Y : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (hbudget : 2*Y*A+B ≤ ε) (hpass : (k*I)^2 ≤ A*B) :
    (ε-2*B)^2 + 8*Y*(A*B-(k*I)^2) ≤ ε^2-8*Y*(k*I)^2 ∧
    0 ≤ 8*Y*(A*B-(k*I)^2) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hbudget hb]
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hpass)

end Spectral.EdgeRate
