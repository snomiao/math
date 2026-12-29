import Spectral.DirichletODE
import Spectral.Density
import Mathlib.Topology.Order.ProjIcc

/-! Classical Dirichlet spectrum and its weak realization on the
integrating-factor Hilbert space. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def system (a : ℝ) (W : Density) (t : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ x : Point, HasDerivAt u (v x) x ∧
    HasDerivAt v (a^2*u x - t*(W x*u x)) x

def spectrum (a : ℝ) (W : Density) : Set ℝ :=
  {t | 0 < t ∧ ∃ u v : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
    (∃ x : Point, u x ≠ 0) ∧ system a W t u v}

def represent (a : ℝ) (f : ℝ → ℝ) : Space := ∫ y : Point, f y • vector a y

theorem represent_test {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (z : Space) :
    ⟪represent a f,z⟫_ℝ = ∫ y : Point, f y * ⟪z,vector a y⟫_ℝ := by
  have hi : Integrable (fun y : Point => f y • vector a y) volume :=
    point_integrable ((hf.comp continuous_subtype_val).smul (continuous_vector ha))
  rw [real_inner_comm,represent,← integral_inner hi]
  simp only [real_inner_smul_right]

theorem represent_value {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (x : Point) :
    ⟪represent a f,vector a x⟫_ℝ = state a f x := by
  have eq : response a f 0 = ∫ y : Point, green a y*f y := by
    have h := response_green ha hf left
    change response a f 0 = ∫ y : Point, green a |0-y.val| * f y at h
    rw [h]
    apply integral_congr_ae
    filter_upwards with y
    rw [zero_sub,abs_neg,abs_of_nonneg y.property.1]
  have hg : Continuous (green a) := by unfold green; fun_prop
  rw [represent_test ha hf,state,eq,response_green ha hf x,
    ← integral_div,← integral_mul_const,
    ← integral_sub (point_integrable (by fun_prop)) (point_integrable (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with y
  rw [gram ha]
  ring

theorem weak_state {a t : ℝ} {W : Density} {u : Space} (ha : 0 < a)
    (he : ∀ z, ⟪u,z⟫_ℝ = t*mixed (vector a) volume W u z) :
    ∃ U V : ℝ → ℝ, U 0 = 0 ∧ U 1 = 0 ∧ system a W t U V ∧
      ∀ x : Point, U x = ⟪u,vector a x⟫_ℝ := by
  let f := IccExtend (show (0 : ℝ) ≤ 1 by norm_num)
    (fun y : Point => t * (W y * ⟪u,vector a y⟫_ℝ))
  have hf : Continuous f := continuous_IccExtend_iff.mpr
    (continuous_const.mul (W.continuous.mul (continuous_const.inner (continuous_vector ha))))
  have hfy (y : Point) : f y = t * (W y * ⟪u,vector a y⟫_ℝ) := IccExtend_val _ _ _
  have eq (x : Point) : state a f x = ⟪u,vector a x⟫_ℝ := by
    rw [← represent_value ha hf,represent_test ha hf,he (vector a x),mixed,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [hfy]
    ring
  obtain ⟨h₁,h₂,hd⟩ := state_solves ha hf
  refine ⟨state a f,speed a f,h₁,h₂,?_,eq⟩
  intro x
  have h := hd x x.property
  rw [hfy,← eq] at h
  exact h

theorem spectrum_eq {a : ℝ} (ha : 0 < a) (W : Density) :
    spectrum a W = eigenvalues (vector a) volume W := by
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
    have ode : dirODE a f u v := by
      refine ⟨hu,hv,?_⟩
      intro y hy
      have ey : f y = t*(W ⟨y,hy⟩*u y) := hfy ⟨y,hy⟩
      rw [ey]
      exact hd ⟨y,hy⟩
    have hl (y : Point) : ⟪represent a f,vector a y⟫_ℝ = u y :=
      (represent_value ha hf y).trans (state_unique ha hf ode y)
    refine ⟨ht,represent a f,?_,?_⟩
    · intro hz
      exact hx (by rw [← hl x,hz,inner_zero_left])
    · intro z
      rw [represent_test ha hf,mixed,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hfy,hl]
      ring
  · rintro ⟨ht,u,hu,he⟩
    obtain ⟨U,V,h₀,h₁,h,eq⟩ := weak_state ha he
    refine ⟨ht,U,V,h₀,h₁,?_,h⟩
    by_contra! hz
    have hzero (x : Point) : ⟪u,vector a x⟫_ℝ = 0 := (eq x).symm.trans (hz x)
    have hi := he u
    simp [mixed,hzero] at hi
    exact hu hi

end Spectral.Dirichlet
