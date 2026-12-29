import Spectral.Kernel
import Mathlib.Tactic.Module

/-! Dirichlet evaluation vectors. Projecting the periodic kernel off
one endpoint kills both traces. The integrating-factor formula relates
the result to orthogonal increments of the exponential primitives. -/
noncomputable section
open Real Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def left : Point := ⟨0,by simp⟩
def right : Point := ⟨1,by simp⟩

def vector (a : ℝ) (x : Point) : Space :=
  kernel a x - (green a x.val / green a 0) • kernel a left

theorem green_pos {a : ℝ} (ha : 0 < a) : 0 < green a 0 :=
  (green_min ha 0).1.trans_le (green_min ha 0).2

theorem endpoint_inner {a : ℝ} (ha : 0 < a) (x : Point) :
    ⟪kernel a x, kernel a left⟫_ℝ = green a x := by
  rw [kernel_inner ha]
  simp [left,abs_of_nonneg x.property.1]

theorem continuous_vector {a : ℝ} (ha : 0 < a) : Continuous (vector a) := by
  have h := continuous_kernel ha
  unfold vector green
  fun_prop

theorem left_value {a : ℝ} (ha : 0 < a) : vector a left = 0 := by
  unfold vector
  change kernel a left - (green a 0 / green a 0) • kernel a left = 0
  rw [div_self (green_pos ha).ne',one_smul,sub_self]

theorem orth {a : ℝ} (ha : 0 < a) (x : Point) :
    ⟪vector a x,kernel a left⟫_ℝ = 0 := by
  rw [vector,inner_sub_left,real_inner_smul_left,kernel_diag ha,endpoint_inner ha,
    div_mul_cancel₀ _ (green_pos ha).ne',sub_self]

theorem gram {a : ℝ} (ha : 0 < a) (x y : Point) :
    ⟪vector a x,vector a y⟫_ℝ =
      green a |x.val-y.val| - (green a x / green a 0)*green a y := by
  conv_lhs => rhs; unfold vector
  rw [inner_sub_right,real_inner_smul_right,orth ha,mul_zero,sub_zero,vector,
    inner_sub_left,real_inner_smul_left,kernel_inner ha,real_inner_comm (kernel a y),
    endpoint_inner ha]

theorem green_flip (a x : ℝ) : green a (1-x) = green a x := by
  unfold green
  rw [show a*(1/2-(1-x)) = -(a*(1/2-x)) by ring,cosh_neg]

theorem right_value {a : ℝ} (ha : 0 < a) : vector a right = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [gram ha,sub_self,abs_zero]
  have h : green a right.val = green a 0 := by simpa [right] using green_flip a 0
  rw [h,div_self (green_pos ha).ne',one_mul,sub_self]

def size (a x : ℝ) := (exp (a*x)^2-1)/(2*a)

theorem size_zero (a : ℝ) : size a 0 = 0 := by simp [size]

theorem size_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < size a x := by
  have e := one_lt_exp_iff.mpr (mul_pos ha hx)
  exact div_pos (by nlinarith) (by positivity)

theorem size_mono {a : ℝ} (ha : 0 < a) : StrictMono (size a) := by
  intro x y h
  have h₁ := exp_lt_exp.mpr (mul_lt_mul_of_pos_left h ha)
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (pow_lt_pow_left₀ h₁ (exp_pos _).le (by decide : 2 ≠ 0)) _)
    (by positivity)

theorem endpoint_factor {a : ℝ} (ha : 0 < a) :
    primitive a 1 = (exp a - 1) • kernel a left := by
  have h : primitive a 0 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [primitive_inner ha le_rfl le_rfl]
    exact size_zero a
  have he : exp a - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr ha).ne'
  simp only [kernel,left,mul_zero,exp_zero,inv_one,one_smul,h,zero_add]
  rw [smul_inv_smul₀ he]

theorem bridge {a : ℝ} (ha : 0 < a) (x : Point) :
    vector a x = (exp (a*x))⁻¹ •
      (primitive a x - (size a x / size a 1) • primitive a 1) := by
  let v := primitive a x - (size a x / size a 1) • primitive a 1
  have hv : ⟪v,primitive a 1⟫_ℝ = 0 := by
    unfold v
    rw [inner_sub_left,real_inner_smul_left]
    change ⟪primitive a x,primitive a 1⟫_ℝ -
      (size a x / size a 1)*⟪primitive a 1,primitive a 1⟫_ℝ = _
    rw [primitive_inner ha x.property.1 x.property.2,primitive_inner ha zero_le_one le_rfl]
    change size a x - (size a x / size a 1)*size a 1 = 0
    rw [div_mul_cancel₀ _ (size_pos ha zero_lt_one).ne', sub_self]
  have he : exp a - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr ha).ne'
  rw [endpoint_factor ha, real_inner_smul_right] at hv
  have hv' := (mul_eq_zero.mp hv).resolve_left he
  let b := (exp (a*x))⁻¹ * (1+(size a x/size a 1)*(exp a-1))
  have hk : kernel a x = (exp (a*x))⁻¹ • v + b • kernel a left := by
    unfold v b
    conv_lhs => unfold kernel
    rw [endpoint_factor ha,inv_smul_smul₀ he]
    module
  have hg : green a x / green a 0 = b := by
    rw [div_eq_iff (green_pos ha).ne',← endpoint_inner ha,hk,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,hv',kernel_diag ha,mul_zero,zero_add]
  rw [vector,hk,hg,add_sub_cancel_right]

end Spectral.Dirichlet
