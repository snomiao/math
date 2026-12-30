import Spectral.Small
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Attraction by a nonnegative measure. The small-budget result uses
a bound on the Hessian remainder. The large-budget comparisons use
bounds on the ground integral and the upper transfer residual. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace Spectral.Attractive

/-- The kernel on the complement of the constants at zero mass. -/
def G (x y : ℝ) := (x^2+y^2)/2-max x y+1/3

theorem dipole (x y : ℝ) : G x x+G y y-2*G x y = |x-y| := by
  unfold G
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),max_self,max_self]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),max_self,max_self]
    ring

abbrev I := Icc (0:ℝ) 1

variable (ν : Measure I) [IsProbabilityMeasure ν]

private theorem integrable_cont {f : I → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_row {f : I → I → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂ν) := by
  simpa using continuous_parametric_integral_of_continuous
    (μ := ν) (f := f) hf isCompact_univ

/-- A probability whose mean pair distance is zero is concentrated
at a point, with no assumption on the size of its support. -/
theorem distance_zero
    (h : (∫ x, ∫ y, |(x:ℝ)-y| ∂ν ∂ν) ≤ 0) : ∃ x, ν = Measure.dirac x := by
  have hc := continuous_row ν (f := fun x y => |(x:ℝ)-y|)
    (by unfold Function.uncurry; fun_prop)
  have hn : 0 ≤ fun x : I => ∫ y, |(x:ℝ)-y| ∂ν :=
    fun x => integral_nonneg fun y => abs_nonneg _
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg hn (integrable_cont ν hc)).mp
    (le_antisymm h (integral_nonneg hn))).exists
  have hrow : (∫ y, |(x:ℝ)-y| ∂ν) = 0 := hx
  have hy : ∀ᵐ y ∂ν, y = x := by
    have hz := (integral_eq_zero_iff_of_nonneg
      (f := fun y : I => |(x:ℝ)-y|) (fun y => abs_nonneg _)
      (integrable_cont ν (by fun_prop))).mp hrow
    filter_upwards [hz] with y hxy
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hxy)).symm
  refine ⟨x,Measure.ext ?_⟩
  intro s hs
  rw [Measure.dirac_apply' x hs]
  by_cases hx' : x ∈ s
  · have e : s =ᶠ[ae ν] univ := by
      filter_upwards [hy] with y he
      rw [he]
      exact propext ⟨fun _ => trivial, fun _ => hx'⟩
    rw [measure_congr e]
    simp [hx']
  · have e : s =ᶠ[ae ν] (∅ : Set I) := by
      filter_upwards [hy] with y he
      rw [he]
      exact propext ⟨hx',fun h => False.elim h⟩
    rw [measure_congr e]
    simp [hx']

/-- Centering a continuous quadratic kernel. The right side averages
the quadratic form on differences of evaluations. -/
theorem center (H : I → I → ℝ) (h : Continuous (Function.uncurry H)) :
    (∫ x, ∫ y, H x x+H y y-2*H x y ∂ν ∂ν) =
    2*((∫ x, H x x ∂ν) - ∫ x, ∫ y, H x y ∂ν ∂ν) := by
  have hd : Integrable (fun x => H x x) ν := integrable_cont ν
    (h.comp (continuous_id.prodMk continuous_id))
  have hr := integrable_cont ν (continuous_row ν h)
  have identity (x : I) : (∫ y, H x x+H y y-2*H x y ∂ν) =
      H x x + (∫ y, H y y ∂ν) - 2*(∫ y, H x y ∂ν) := by
    have hi : Integrable (H x) ν := integrable_cont ν
      (h.comp (continuous_const.prodMk continuous_id))
    rw [integral_sub (f := fun y => H x x + H y y) ((integrable_const (H x x)).add hd) (hi.const_mul 2),
      integral_add (integrable_const (H x x)) hd, integral_const_mul]
    simp
  simp_rw [identity]
  rw [integral_sub (f := fun x => H x x + (∫ y, H y y ∂ν)) (hd.add (integrable_const _)) (hr.const_mul 2),
    integral_add hd (integrable_const _), integral_const_mul]
  simp
  ring

/-- Averaging the upper error and the positive Green contribution
forces a single site at a maximum. -/
theorem single_site {J : I → ℝ} {v C b : ℝ}
    (hJ : Continuous J) (optimal : ∀ x, J x ≤ v) (hc : 0 < C) (hb : 0 ≤ b)
    (remainder : C*(∫ x, ∫ y, |(x:ℝ)-y| ∂ν ∂ν)+b ≤
      (∫ x, J x ∂ν)-v) : ∃ x, ν = Measure.dirac x := by
  have le : (∫ x, J x ∂ν) ≤ v := by
    simpa using integral_mono (integrable_cont ν hJ) (integrable_const v) optimal
  apply distance_zero ν
  exact nonpos_of_mul_nonpos_right (by linarith only [le,hb,remainder]) hc

/-- The Green kernel contributes exactly half the mean distance
when the diagonal average is compared with the quadratic energy. -/
theorem green_variance :
    (∫ x, ∫ y, |(x:ℝ)-y| ∂ν ∂ν) =
    2*((∫ x, G x x ∂ν) - ∫ x, ∫ y, G x y ∂ν ∂ν) := by
  have h := center ν (fun x y => G x y)
    (by unfold Function.uncurry G; fun_prop)
  simp_rw [dipole] at h
  exact h

/-- Integrate the local comparison on the support. Here A includes
the ground contribution, upper mode and Taylor error. -/
theorem comparison (A : I → I → ℝ) (ha : Continuous (Function.uncurry A))
    {C : ℝ} (h : ∀ᵐ x : I ∂ν, ∀ᵐ y : I ∂ν, C*|(x:ℝ)-y| ≤ A x y) :
    C*(∫ x, ∫ y, |(x:ℝ)-y| ∂ν ∂ν) ≤ (∫ x, ∫ y, A x y ∂ν ∂ν) := by
  have hd := continuous_row ν (f := fun x y => |(x:ℝ)-y|)
    (by unfold Function.uncurry; fun_prop)
  rw [← integral_const_mul]
  apply integral_mono_ae ((integrable_cont ν hd).const_mul C)
    (integrable_cont ν (continuous_row ν ha))
  filter_upwards [h] with x hx
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_cont ν (by fun_prop))
    (integrable_cont ν (ha.comp (continuous_const.prodMk continuous_id))) hx

/-- The zero-cut comparison for one side. E is the shifted
energy and V is the squared maximum on the side. -/
theorem cut {E B m U V : ℝ} (hn : 0 ≤ E) (hu : 0 ≤ U) (hv : U ≤ V)
    (he : (B-m)*V ≤ E) : (B-m)*U ≤ E := by
  rcases le_total B m with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hu).trans hn
  exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h)).trans he

theorem cost_of_distance {M K k S : ℝ}
    (hm : 0 < M) (hk : 0.98*M ≤ k) (hK : M ≤ K) (le : k ≤ K)
    (hs : 0.49*S ≤ 1.01*(K-k)) :
    S ≤ 13*(K^2-k^2)/(12*M) := by
  rw [le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right (show 1.98*M ≤ K+k by linarith only [hK,hk])
    (sub_nonneg.mpr le)
  linarith only [h,mul_le_mul_of_nonneg_right hs hm.le,
    mul_nonneg hm.le (sub_nonneg.mpr le)]

theorem residual_bound {M T S : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 0.46)
    (hp : 0 < T) (hm : 8*T ≤ M) :
    T*S+M*S/(1-S) ≤ 2*M*S := by
  have hM : 0 < M := by linarith
  have h : M*S/(1-S) ≤ 15/8*M*S := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hs' (mul_nonneg hM.le hs),
      mul_nonneg hM.le hs]
  linarith only [h,mul_le_mul_of_nonneg_right hm hs]

/-- Compare the two transfer residuals using the elementary
chord estimate throughout the last half wave. -/
theorem upper_rise {M T S t b Q R : ℝ} (ht : b ≤ t) (ht' : t ≤ T)
    (hb : t-b ≤ π/2) (hp : π ≤ T) (hm : 8*T ≤ M)
    (hr : M ≤ R)
    (residual : R*sin (t-b)-(t-b)*sin Q ≤ 2*M*S) :
    t^2-b^2 ≤ 7*T*S := by
  have hT := pi_pos.trans_le hp
  have hM : 0 < M := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (sin_le_one Q) (sub_nonneg.mpr ht)
  have h₂ := mul_le_mul (Real.mul_le_sin (sub_nonneg.mpr ht) hb) hr
    hM.le (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht) (by linarith [pi_pos]))
  have h₃ : 4/7 ≤ 2/π - 1/M := by
    have h₄ : 1/M ≤ 1/(8*π) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h₅ : 4/7 ≤ 2/π - 1/(8*π) := by
      have := pi_pos
      field_simp
      linarith only [Real.pi_lt_d2]
    linarith only [h₄,h₅]
  have h₆ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hM.le (sub_nonneg.mpr ht))
  have e : 1/M*(M*(t-b)) = t-b := by field_simp
  have h : t-b ≤ 7/2*S := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [residual,h₁,h₂,h₆,e]
  linarith only [mul_le_mul_of_nonneg_right (show t+b ≤ 2*T by linarith only [ht,ht'])
    (sub_nonneg.mpr ht),mul_le_mul_of_nonneg_left h hT.le]

/-- The same estimate gives rigidity and linear stability. The
variable A is the rise of the upper level above the endpoint trial. -/
theorem large_deficit {M T S D A c : ℝ} (ht : 0 < T) (hm : 8*T ≤ M)
    (hc : 1 ≤ c) (hd : 0 ≤ D) (hs : 0 ≤ S)
    (ground : S ≤ 13*D/(12*M)) (upper : A ≤ 7*T*S) :
    5/96*D ≤ c*D-A ∧ S ≤ 104/(5*M)*(c*D-A) := by
  have hp : 0 < M := by linarith
  rw [le_div_iff₀ (by positivity)] at ground
  have h : 5/96*D ≤ c*D-A := by
    linarith only [ground,upper,mul_le_mul_of_nonneg_right hm hs,
      mul_le_mul_of_nonneg_right hc hd]
  refine ⟨h,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,ground]

end Spectral.Attractive
