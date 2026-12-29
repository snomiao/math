import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt

/-! The sharp angular speed bound for a quadratic budget.
The projective direction with vanishing first coordinate is included
by taking the closure of the speed quotients. -/

noncomputable section
namespace Spectral.Angle
open MeasureTheory Set

def top (d x b y : ℝ) : ℝ :=
  (d*x+y+Real.sqrt ((d*x-y)^2+4*d*b^2))/(2*d)

variable {d x b y : ℝ}

theorem top_spec (hd : 0 < d) (x b y : ℝ) :
    x ≤ top d x b y ∧ y ≤ d * top d x b y ∧
    (top d x b y - x) * (d * top d x b y - y) = b^2 := by
  let S := (d*x-y)^2+4*d*b^2
  have pos : 0 ≤ 4*d*b^2 := by positivity
  have hx : d*x-y ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le (by unfold S; linarith)
  have hy : y-d*x ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le (by unfold S; nlinarith)
  have he : (2*d)*top d x b y = d*x+y+Real.sqrt S := by
    unfold top S
    field_simp
  have hg : (Real.sqrt S)^2 = (d*x-y)^2+4*d*b^2 :=
    Real.sq_sqrt (show 0 ≤ S by unfold S; positivity)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hd
    linarith
  · linarith
  · apply mul_left_cancel₀ (show 4*d ≠ 0 by positivity)
    calc
      4*d*((top d x b y-x)*(d*top d x b y-y)) =
          (2*d*top d x b y - d*x-y)^2 - (d*x-y)^2 := by ring
      _ = 4*d*b^2 := by
        rw [show 2*d*top d x b y-d*x-y = Real.sqrt S by linarith, hg]
        ring

theorem majorant (hd : 0 < d) (x b y p : ℝ) :
    x + 2*b*p + y*p^2 ≤ top d x b y * (1+d*p^2) := by
  obtain ⟨hx,hy,he⟩ := top_spec hd x b y
  rcases hy.eq_or_lt with e|lt
  · have hb : b = 0 := by
      rw [← e, sub_self, mul_zero] at he
      exact sq_eq_zero_iff.mp he.symm
    linarith [congrArg (fun z => z*p^2) e, congrArg (fun z => z*p) hb]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith [sq_nonneg ((d * top d x b y - y)*p-b)]

theorem exact_bound {H ν u v A B p : ℝ}
    (e : H = v^2 + A*u^2 + (ν-B*u^2)*p^2)
    (stat : (ν-B*u^2)*p = b*u*v) (pos : B*u^2 ≤ ν) (r : ℝ) :
    H + ν*r^2 - (v^2+(A+B*r^2)*u^2+2*b*r*u*v) =
      (ν-B*u^2)*(r-p)^2 ∧
    v^2+(A+B*r^2)*u^2+2*b*r*u*v ≤ H + ν*r^2 := by
  have eq : H + ν*r^2 - (v^2+(A+B*r^2)*u^2+2*b*r*u*v) =
      (ν-B*u^2)*(r-p)^2 := by
    rw [e]
    linarith [congrArg (fun z => z*r) stat]
  exact ⟨eq, sub_nonneg.mp (eq.symm ▸ mul_nonneg (sub_nonneg.mpr pos) (sq_nonneg (r-p)))⟩

def speed (A B T t p : ℝ) : ℝ :=
  Real.cos t ^ 2 + 2*(T*Real.sin t*Real.cos t)*p + (A+B*p^2)*Real.sin t ^ 2

def envelope (A B T d t : ℝ) : ℝ :=
  top d (Real.cos t ^ 2 + A*Real.sin t ^ 2)
    (T * Real.sin t * Real.cos t) (B * Real.sin t ^ 2)

theorem speed_bound (A B T : ℝ) (hd : 0 < d) (t p : ℝ) :
    speed A B T t p ≤ envelope A B T d t * (1+d*p^2) := by
  unfold speed envelope
  linarith [majorant hd (Real.cos t ^ 2 + A*Real.sin t ^ 2)
    (T * Real.sin t * Real.cos t) (B * Real.sin t ^ 2) p]

theorem envelope_pos {A : ℝ} (ha : 0 < A) (B T : ℝ) (hd : 0 < d) (t : ℝ) :
    0 < envelope A B T d t := by
  refine lt_of_lt_of_le ?_ (top_spec hd _ _ _).1
  rcases eq_or_ne (Real.sin t) 0 with hs|hs
  · rw [hs]
    have he := Real.sin_sq_add_cos_sq t
    rw [hs] at he
    linarith
  · positivity

theorem envelope_continuous (A B T d : ℝ) :
    Continuous (envelope A B T d) := by
  unfold envelope top
  fun_prop (disch := positivity)


/-- Integrating a primitive of the reciprocal envelope avoids any
assumption of monotonicity of the angle. -/
theorem angle_bound {A B T C : ℝ} (ha : 0 < A) (hd : 0 < d)
    {θ p : ℝ → ℝ} (hp : Continuous p) (hc : Continuous θ)
    (de : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt θ (speed A B T (θ x) (p x)) x)
    (budget : (∫ x in (0:ℝ)..1, (p x)^2) ≤ C) :
    (∫ t in θ 0..θ 1, (envelope A B T d t)⁻¹) ≤ 1+d*C := by
  let f := fun t => (envelope A B T d t)⁻¹
  have cf : Continuous f :=
    (envelope_continuous A B T d).inv₀ (fun t => (envelope_pos ha B T hd t).ne')
  let g := fun x => f (θ x) * speed A B T (θ x) (p x)
  have cg : Continuous g := by
    apply (cf.comp hc).mul
    unfold speed
    fun_prop
  have cp : Continuous (fun x => 1+d*(p x)^2) := by fun_prop
  let J := fun y => ∫ t in θ 0..y, f t
  have der : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (J ∘ θ) (g x) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have dh : HasDerivAt J (f (θ x)) (θ x) :=
      intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
        (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
    exact dh.comp x (de x hx)
  have step : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ 1+d*(p x)^2 := by
    intro x _
    exact (inv_mul_le_iff₀ (envelope_pos ha B T hd (θ x))).mpr
      (speed_bound A B T hd (θ x) (p x))
  have cmp := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (cg.intervalIntegrable 0 1) (cp.intervalIntegrable 0 1) step
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (cg.intervalIntegrable 0 1),
    intervalIntegral.integral_add (μ := volume) (intervalIntegrable_const (c := (1:ℝ)))
      ((show Continuous (fun x => d * (p x)^2) by fun_prop).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at cmp
  simp only [Function.comp_apply, J, intervalIntegral.integral_same, sub_zero, one_smul] at cmp
  exact cmp.trans (add_le_add_left (mul_le_mul_of_nonneg_left budget hd.le) 1)

end Spectral.Angle
