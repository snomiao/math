import Spectral.Rows

/-! Periodic inverse of u' + c u and factorization of the second order
equation. Derivatives at endpoints are taken using real extensions. -/
noncomputable section
open Set MeasureTheory Real
namespace Spectral.Circle

def accum (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, exp (c*y)*f y

def solve (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (-(c*x)) * (accum c f x + accum c f 1 / (exp c - 1))

theorem solve_periodic {c : ℝ} (h : c ≠ 0) (f : ℝ → ℝ) :
    solve c f 0 = solve c f 1 := by
  have hn : exp c - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  have h₀ : accum c f 0 = 0 := by simp [accum]
  unfold solve
  rw [h₀,mul_zero,mul_one,neg_zero,exp_zero,exp_neg]
  field_simp
  ring

theorem solve_deriv (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (solve c f) (f x - c * solve c f x) x := by
  have hc : Continuous (fun y => exp (c*y)*f y) := by fun_prop
  have hd : HasDerivAt (accum c f) (exp (c*x)*f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := ((hasDerivAt_id' x).const_mul c).neg.exp
  convert he.mul (hd.add_const (accum c f 1 / (exp c - 1))) using 1
  unfold solve
  simp only [Pi.neg_apply,exp_neg]
  have hp := exp_ne_zero (c*x)
  field_simp
  ring

theorem solve_unique {c : ℝ} (h : c ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    (u : ℝ → ℝ) (hp : u 0 = u 1)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (f x - c*u x) x)
    (x : Point) : solve c f x = u x := by
  have hn : exp c - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  have hi (t : Point) : accum c f t = exp (c*t)*u t-u 0 := by
    have hm (y : ℝ) (hy : y ∈ uIcc (0:ℝ) t.val) :
        HasDerivAt (fun z => exp (c*z)*u z) (exp (c*y)*f y) y := by
      rw [uIcc_of_le t.property.1] at hy
      have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans t.property.2⟩
      convert ((hasDerivAt_id' y).const_mul c).exp.mul (hd y hy') using 1
      ring
    have hcont : Continuous (fun y => exp (c*y)*f y) := by fun_prop
    unfold accum
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hm (hcont.intervalIntegrable _ _)]
    simp
  have h₁ := hi ⟨1,zero_le_one,le_rfl⟩
  change accum c f 1 = exp (c*1)*u 1 - u 0 at h₁
  rw [mul_one,← hp] at h₁
  have hv : accum c f 1 / (exp c - 1) = u 0 := by
    rw [div_eq_iff hn,h₁]
    ring
  rw [solve,hv,hi,sub_add_cancel,exp_neg,inv_mul_cancel_left₀ (exp_ne_zero _)]

def response (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (solve a f x - solve (-a) f x) / (2*a)

def velocity (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(solve a f x + solve (-a) f x) / 2

def periodicODE (a : ℝ) (f u v : ℝ → ℝ) : Prop :=
  u 0 = u 1 ∧ v 0 = v 1 ∧ ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt u (v x) x ∧ HasDerivAt v (a^2*u x - f x) x

theorem response_solves {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    periodicODE a f (response a f) (velocity a f) := by
  refine ⟨?_,?_,?_⟩
  · simp only [response,solve_periodic ha.ne',solve_periodic (neg_ne_zero.mpr ha.ne')]
  · simp only [velocity,solve_periodic ha.ne',solve_periodic (neg_ne_zero.mpr ha.ne')]
  · intro x _
    constructor
    · convert ((solve_deriv a hf x).sub (solve_deriv (-a) hf x)).div_const (2*a) using 1
      unfold velocity
      field_simp
      ring
    · convert ((solve_deriv a hf x).add (solve_deriv (-a) hf x)).neg.div_const 2 using 1
      unfold response
      field_simp
      ring

theorem response_unique {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    {u v : ℝ → ℝ} (h : periodicODE a f u v) (x : Point) :
    response a f x = u x := by
  have h₁ : solve a f x = a*u x-v x := by
    apply solve_unique ha.ne' hf (fun y => a*u y-v y) (by simp only [h.1,h.2.1])
    intro y hy
    obtain ⟨d,e⟩ := h.2.2 y hy
    convert (d.const_mul a).sub e using 1
    ring
  have h₂ : solve (-a) f x = -a*u x-v x := by
    apply solve_unique (neg_ne_zero.mpr ha.ne') hf (fun y => -a*u y-v y) (by simp only [h.1,h.2.1])
    intro y hy
    obtain ⟨d,e⟩ := h.2.2 y hy
    convert (d.const_mul (-a)).sub e using 1
    ring
  rw [response,h₁,h₂]
  field_simp
  ring

end Spectral.Circle
