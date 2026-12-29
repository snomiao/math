import Spectral.Recovery
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Realization of the periodic Green kernel in the energy coordinate
f = u' + a u. Functions on [0,1] are extended by zero in the ambient
real L² space. The evaluation vectors are given by integrating factors. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spectral.Circle

abbrev Space := Lp ℝ 2 (volume : Measure ℝ)
abbrev Point := Icc (0 : ℝ) 1

def segment (a t : ℝ) : ℝ → ℝ :=
  (Icc 0 t).indicator (fun x => exp (a*x))

theorem segment_mem (a t : ℝ) : MemLp (segment a t) 2 volume := by
  unfold segment
  apply (memLp_indicator_iff_restrict measurableSet_Icc).mpr
  rcases le_total 0 a with h | h
  · exact MonotoneOn.memLp_isCompact isCompact_Icc
      (fun _ _ _ _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx h))
  · exact AntitoneOn.memLp_isCompact isCompact_Icc
      (fun _ _ _ _ hx => exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx h))

def primitive (a t : ℝ) : Space := (segment_mem a t).toLp _

def kernel (a : ℝ) (t : Point) : Space :=
  (exp (a*t))⁻¹ • (primitive a t + (exp a-1)⁻¹ • primitive a 1)

theorem primitive_inner {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ y) :
    ⟪primitive a x, primitive a y⟫_ℝ = (exp (a*x)^2-1)/(2*a) := by
  rw [L2.inner_def]
  have e : (fun t => ⟪primitive a x t, primitive a y t⟫_ℝ) =ᵐ[volume]
      (Icc 0 x).indicator (fun t => exp (2*a*t)) := by
    filter_upwards [(segment_mem a x).coeFn_toLp, (segment_mem a y).coeFn_toLp] with t ht hu
    unfold primitive
    rw [ht,hu]
    by_cases hm : t ∈ Icc 0 x
    · have hn := Icc_subset_Icc_right h hm
      simp only [segment, indicator_of_mem hm, indicator_of_mem hn, RCLike.inner_apply,
        conj_trivial, show 2*a*t = a*t+a*t by ring, exp_add]
    · simp [segment, indicator_of_notMem hm]
  rw [integral_congr_ae e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_comp_mul_left exp
      (show 2*a ≠ 0 by positivity), integral_exp]
  rw [show 2*a*x = a*x+a*x by ring, exp_add, mul_zero, exp_zero, smul_eq_mul]
  ring

theorem green_as_exp {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    green a (y-x) =
      (exp a*exp (a*x)^2+exp (a*y)^2)/(2*a*(exp a-1)*exp (a*x)*exp (a*y)) := by
  have h₁ : 0 < exp a - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  have h₂ : 0 < exp (a/2) - exp (-(a/2)) :=
    sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have h₃ : exp a = exp (a/2)^2 := by
    rw [sq, ← exp_add, add_halves]
  unfold green
  rw [cosh_eq,sinh_eq,show a*(1/2-(y-x)) = a/2+a*x-a*y by ring,
    exp_neg (a/2+a*x-a*y),exp_sub,exp_add]
  field_simp
  rw [h₃, exp_neg]
  field_simp

theorem kernel_inner_of_le {a : ℝ} (ha : 0 < a) (x y : Point) (h : x ≤ y) :
    ⟪kernel a x, kernel a y⟫_ℝ = green a (y.val-x.val) := by
  have he : 0 < exp a - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  simp only [kernel, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
  rw [primitive_inner ha x.property.1 h, primitive_inner ha x.property.1 x.property.2,
    real_inner_comm (primitive a y) (primitive a 1), primitive_inner ha y.property.1 y.property.2,
    primitive_inner ha zero_le_one le_rfl, mul_one, green_as_exp ha]
  field_simp
  ring

theorem kernel_inner {a : ℝ} (ha : 0 < a) (x y : Point) :
    ⟪kernel a x, kernel a y⟫_ℝ = green a |x.val-y.val| := by
  rcases le_total x.val y.val with h|h
  · rw [kernel_inner_of_le ha x y h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [real_inner_comm, kernel_inner_of_le ha y x h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem kernel_diag {a : ℝ} (ha : 0 < a) (x : Point) :
    ⟪kernel a x, kernel a x⟫_ℝ = green a 0 := by
  simp [kernel_inner ha]

theorem kernel_dist {a : ℝ} (ha : 0 < a) (x y : Point) :
    dist (kernel a x) (kernel a y) =
      √(green a 0-2*green a |x.val-y.val|+green a 0) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, kernel_diag ha,
    kernel_diag ha, kernel_inner ha]

theorem continuous_kernel {a : ℝ} (ha : 0 < a) : Continuous (kernel a) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous (fun y : Point => dist (kernel a y) (kernel a x)) := by
    simp_rw [kernel_dist ha]
    unfold green
    fun_prop
  simpa using hc.tendsto x

/-- A sharp signed-measure theorem with no abstract kernel hypotheses. -/
theorem minimum {a s : ℝ} (ha : 0 < a) (hs : green a 0 * s < 1) :
    IsLeast {r | measureBudget (kernel a) s r} (radius (green a 0) (1/(4*a^2)) s) := by
  refine periodic_measure ha _ (continuous_kernel ha) (fun x y => |x.val-y.val|)
    (by simp) (kernel_inner ha) ⟨0,by simp⟩ ⟨1/2,by constructor <;> norm_num⟩ ?_ hs
  norm_num

end Spectral.Circle
