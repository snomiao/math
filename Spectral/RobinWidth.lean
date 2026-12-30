import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two inverse functions that describe the curvature at a
single transverse change. Both use the same equation in log height. -/

noncomputable section
namespace Spectral.RobinWidth
open Set Filter Real

def phase (t : ℝ) := t + exp t - 1

theorem increasing : StrictMono phase := by
  intro x y h
  unfold phase
  linarith only [h,exp_lt_exp.mpr h]

theorem onto : Function.Surjective phase := by
  intro x
  let a := min x 0
  let b := max x 0
  have ha : exp a ≤ 1 := exp_le_one_iff.mpr (min_le_right _ _)
  have hb : 1 ≤ exp b := one_le_exp_iff.mpr (le_max_right _ _)
  have h : a ≤ b := (min_le_left x 0).trans (le_max_left x 0)
  have w : x ∈ Icc (phase a) (phase b) := by
    unfold phase
    have l : a ≤ x := min_le_left _ _
    have r : x ≤ b := le_max_left _ _
    constructor <;> linarith only [ha,hb,l,r]
  have c : Continuous phase := (continuous_id.add continuous_exp).sub continuous_const
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc h c.continuousOn w
  exact ⟨t,ht⟩

def inverse : ℝ ≃o ℝ := increasing.orderIsoOfSurjective phase onto

theorem right (x : ℝ) : phase (inverse.symm x) = x := inverse.apply_symm_apply x

theorem derivative (x : ℝ) :
    HasDerivAt inverse.symm (1+exp (inverse.symm x))⁻¹ x := by
  have hd (t : ℝ) : HasDerivAt phase (1+exp t) t :=
    ((hasDerivAt_id' t).add (hasDerivAt_exp t)).sub_const 1
  exact HasDerivAt.of_local_left_inverse inverse.symm.continuous.continuousAt
    (hd _) (by positivity) (Eventually.of_forall right)

def gap (x : ℝ) := exp (inverse.symm x)
def edge (x : ℝ) := exp (-inverse.symm (-x))

theorem gap_eq (x : ℝ) : log (gap x) + gap x - 1 = x := by
  rw [gap,log_exp]
  exact right x

theorem edge_eq (x : ℝ) : log (edge x) + 1 - 1/edge x = x := by
  rw [edge,log_exp,one_div,exp_neg,inv_inv]
  have h := right (-x)
  unfold phase at h
  linarith only [h]

theorem gap_iff (x : ℝ) {t : ℝ} (ht : 0 < t) :
    log t + t - 1 = x ↔ t = gap x := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ gap_eq x⟩
  have l : phase (log t) = x := by simpa [phase,exp_log ht] using h
  have he := increasing.injective (l.trans (right x).symm)
  rw [gap,← he,exp_log ht]

theorem edge_iff (x : ℝ) {t : ℝ} (ht : 0 < t) :
    log t + 1 - 1/t = x ↔ t = edge x := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ edge_eq x⟩
  have l : phase (-log t) = -x := by
    rw [phase,exp_neg,exp_log ht]
    rw [one_div] at h
    linarith only [h]
  have he := increasing.injective (l.trans (right (-x)).symm)
  rw [edge,← he,neg_neg,exp_log ht]

theorem gap_der (x : ℝ) : HasDerivAt gap (gap x/(1+gap x)) x := by
  simpa [gap,div_eq_mul_inv] using (derivative x).exp

theorem edge_der (x : ℝ) : HasDerivAt edge (edge x/(1+1/edge x)) x := by
  have hd := (((derivative (-x)).comp x (hasDerivAt_id' x).neg).neg).exp
  convert hd using 1
  simp [edge,exp_neg,div_eq_mul_inv]

def curvature (a b t : ℝ) := (a+t*b)/(1+t)

theorem value {a b r x k : ℝ} (hr : 0 < r)
    (variation : (1+r)*x=r) (slope : k = a-(a-b)*x) :
    k = curvature a b r := by
  rw [slope,curvature]
  apply (eq_div_iff (by positivity : 1+r ≠ 0)).mpr
  linarith only [congrArg (fun y => (a-b)*y) variation]

theorem curvature_strict {a b : ℝ} (h : b < a) :
    StrictAntiOn (curvature a b) (Ioi 0) := by
  intro s hs t ht he
  change 0 < s at hs
  change 0 < t at ht
  unfold curvature
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

end Spectral.RobinWidth
