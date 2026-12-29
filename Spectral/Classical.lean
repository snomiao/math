import Spectral.Resolvent
import Spectral.Smooth
import Mathlib.Topology.Order.ProjIcc

/-! Equivalence of the classical and weak periodic spectra, and the
density theorem stated only with the classical differential equation. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Circle

/-- Full positive spectrum defined by the classical differential equation.
Here u and v are real extensions of the state and its derivative. -/
def classical (a : ℝ) (W : Density) : Set ℝ :=
  {t | 0 < t ∧ ∃ u v : ℝ → ℝ, u 0 = u 1 ∧ v 0 = v 1 ∧
    (∃ x : Point, u x ≠ 0) ∧ ∀ x : Point, HasDerivAt u (v x) x ∧
      HasDerivAt v (a^2 * u x - t * (W x * u x)) x}

def lift (a : ℝ) (f : ℝ → ℝ) : Space := ∫ y : Point, f y • kernel a y

theorem lift_test {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (z : Space) :
    ⟪lift a f,z⟫_ℝ = ∫ y : Point, f y * ⟪z,kernel a y⟫_ℝ := by
  have hi : Integrable (fun y : Point => f y • kernel a y) volume :=
    point_integrable ((hf.comp continuous_subtype_val).smul (continuous_kernel ha))
  rw [real_inner_comm,lift,← integral_inner hi]
  simp only [real_inner_smul_right]

theorem lift_value {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (x : Point) :
    ⟪lift a f,kernel a x⟫_ℝ = response a f x := by
  rw [lift_test ha hf,response_green ha hf]
  simp_rw [kernel_inner ha,mul_comm (f _)]

theorem spectrum_eq {a : ℝ} (ha : 0 < a) (W : Density) :
    classical a W = eigenvalues (kernel a) volume W := by
  ext t
  constructor
  · rintro ⟨ht,u,v,hu,hv,⟨x,hx⟩,hd⟩
    have uc : Continuous (fun y : Point => u y) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hd y).1.continuousAt.comp (continuous_subtype_val.continuousAt)
    let f := IccExtend (show (0 : ℝ) ≤ 1 by norm_num) (fun y : Point => t * (W y * u y))
    have hf : Continuous f := continuous_IccExtend_iff.mpr
      (continuous_const.mul (W.continuous.mul uc))
    have hfy (y : Point) : f y = t * (W y * u y) := IccExtend_val _ _ _
    have ode : periodicODE a f u v := by
      refine ⟨hu,hv,?_⟩
      intro y hy
      have hem := hd ⟨y,hy⟩
      have ey : f y = t*(W ⟨y,hy⟩*u y) := hfy ⟨y,hy⟩
      rw [ey]
      exact hem
    have hl (y : Point) : ⟪lift a f,kernel a y⟫_ℝ = u y :=
      (lift_value ha hf y).trans (response_unique ha hf ode y)
    refine ⟨ht,lift a f,?_,?_⟩
    · intro hz
      exact hx (by rw [← hl x,hz,inner_zero_left])
    · intro z
      rw [lift_test ha hf,mixed,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hfy,hl]
      ring
  · rintro ⟨ht,u,hu,he⟩
    let f := IccExtend (show (0 : ℝ) ≤ 1 by norm_num)
      (fun y : Point => t * (W y * ⟪u,kernel a y⟫_ℝ))
    have hf : Continuous f := continuous_IccExtend_iff.mpr
      (continuous_const.mul (W.continuous.mul (continuous_const.inner (continuous_kernel ha))))
    have hfy (y : Point) : f y = t * (W y * ⟪u,kernel a y⟫_ℝ) := IccExtend_val _ _ _
    have eq (x : Point) : response a f x = ⟪u,kernel a x⟫_ℝ := by
      rw [← lift_value ha hf,lift_test ha hf,he (kernel a x),mixed,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hfy]
      ring
    obtain ⟨h₁,h₂,hd⟩ := response_solves ha hf
    refine ⟨ht,response a f,velocity a f,h₁,h₂,?_,?_⟩
    · by_contra! hz
      have hzero (x : Point) : ⟪u,kernel a x⟫_ℝ = 0 := (eq x).symm.trans (hz x)
      have h := he u
      simp [mixed,hzero] at h
      exact hu h
    · intro x
      have h := hd x x.property
      rw [hfy,← eq] at h
      exact h

def classicalCosts (C : Density → Prop) (a s : ℝ) : Set ℝ :=
  {r | ∃ W : Density, C W ∧ changes W ∧ mass W = s ∧
    IsLeast (classical a W) 1 ∧ variation W = r}

theorem classical_diagram (C : Density → Prop) (hC : ∀ W, smoothCore W → C W)
    {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (s < a^2 → IsGLB (classicalCosts C a s) (phase a s) ∧
      phase a s ∉ classicalCosts C a s) ∧
    (a^2 ≤ s → classicalCosts C a s = ∅) := by
  have e : classicalCosts C a s = costs C a s := by
    simp only [classicalCosts,costs,first,spectrum_eq ha]
  rw [e]
  exact diagram C hC ha s

end Spectral.Circle
