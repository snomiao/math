import Spectral.DoubleCost

/-! Angular variation at a periodic doublet. The functional below
is the action of H''+4H, for H=sin(k t) on [-φ,φ] extended by
zero. The two point evaluations are the jumps in H'. -/
noncomputable section
open Real MeasureTheory Set
namespace Spectral.DoubleAngle

def test (φ k : ℝ) (f : ℝ → ℝ) : ℝ :=
  (4-k^2)*(∫ t in -φ..φ, sin (k*t)*f t)+k*(f φ-f (-φ))

theorem even (φ k : ℝ) {f : ℝ → ℝ} (h : ∀ t, f (-t) = f t) :
    test φ k f = 0 := by
  have z := intervalIntegral.integral_comp_neg (f := fun t => sin (k*t)*f t)
    (a := -φ) (b := φ)
  simp only [mul_neg,sin_neg,h,neg_mul,intervalIntegral.integral_neg,neg_neg] at z
  unfold test
  rw [h]
  linarith only [congrArg (fun t => (4-k^2)*t) z]

/-- This version allows any twice differentiable test function
satisfying the harmonic oscillator equation. -/
theorem harmonic {φ k : ℝ} (hk : k*φ = π)
    {f g : ℝ → ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (-4*f t) t) :
    test φ k f = 0 := by
  let P := fun t => g t*sin (k*t)-k*cos (k*t)*f t
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)
  have d : ∀ t ∈ uIcc (-φ) φ,
      HasDerivAt P ((k^2-4)*(sin (k*t)*f t)) t := by
    intro t _
    have h := (hasDerivAt_id' t).const_mul k
    unfold P
    convert ((dg t).mul h.sin).sub ((h.cos.const_mul k).mul (df t)) using 1
    ring
  have c : Continuous (fun t => (k^2-4)*(sin (k*t)*f t)) := by fun_prop
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)
  unfold P at a
  rw [intervalIntegral.integral_const_mul] at a
  simp only [mul_neg,hk,sin_neg,sin_pi,cos_neg,cos_pi] at a
  unfold test
  linarith only [a]

theorem moments {φ k : ℝ} (hk : k*φ = π) :
    test φ k (fun t => cos t^2) = 0 ∧ test φ k (fun t => sin t^2) = 0 ∧
    test φ k (fun t => cos t*sin t) = 0 := by
  refine ⟨even _ _ (by intro t; simp),even _ _ (by intro t; simp),?_⟩
  apply harmonic hk (g := fun t => cos t^2-sin t^2)
  · intro t
    convert (hasDerivAt_cos t).mul (hasDerivAt_sin t) using 1
    ring
  · intro t
    convert ((hasDerivAt_cos t).pow 2).sub ((hasDerivAt_sin t).pow 2) using 1
    ring

theorem self {φ k : ℝ} (hk : k*φ = π) :
    test φ k (fun t => sin (k*t)) = (4-k^2)*φ := by
  have kp : k ≠ 0 := by
    intro h
    rw [h,zero_mul] at hk
    exact pi_ne_zero hk.symm
  let P := fun t => t/2-sin (k*t)*cos (k*t)/(2*k)
  have d : ∀ t ∈ uIcc (-φ) φ, HasDerivAt P (sin (k*t)*sin (k*t)) t := by
    intro t _
    have h := (hasDerivAt_id' t).const_mul k
    unfold P
    convert ((hasDerivAt_id' t).div_const 2).sub ((h.sin.mul h.cos).div_const (2*k)) using 1
    field_simp
    nlinarith only [sin_sq_add_cos_sq (k*t)]
  have c : Continuous (fun t => sin (k*t)*sin (k*t)) := by fun_prop
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)
  unfold P at a
  unfold test
  rw [a]
  simp only [mul_neg,hk,sin_pi,sin_neg]
  ring

theorem nonzero {φ k : ℝ} (hp : 0 < φ) (hk : k*φ = π) (h : 0 < k) :
    ∃ f : ℝ → ℝ, Continuous f ∧ test φ k f ≠ 0 := by
  rcases eq_or_ne (4-k^2) 0 with e|e
  · refine ⟨id,continuous_id,?_⟩
    unfold test
    rw [e]
    simp only [id_eq]
    linarith only [mul_pos h hp]
  exact ⟨fun t => sin (k*t),by fun_prop,by rw [self hk]; exact mul_ne_zero e hp.ne'⟩

def b (k t : ℝ) := -2*(1+cos (k*t))/k
def velocity (k : ℝ) (e j : ℝ → ℝ) (t : ℝ) :=
  -sin (k*t)*e t+b k t*j t
def speed (k : ℝ) (e j : ℝ → ℝ) (t : ℝ) :=
  (-k*cos (k*t)-b k t)*e t+sin (k*t)*j t

theorem equation {e j : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (t : ℝ)
    (de : HasDerivAt e (j t) t) (dj : HasDerivAt j (-e t) t) :
    HasDerivAt (velocity k e j) (speed k e j t) t ∧
    HasDerivAt (speed k e j) ((k^2-4)*sin (k*t)*e t-velocity k e j t) t := by
  have h := (hasDerivAt_id' t).const_mul k
  have hb : HasDerivAt (b k) (2*sin (k*t)) t := by
    unfold b
    convert ((h.cos.const_add 1).const_mul (-2)).div_const k using 1
    field_simp
  constructor
  · unfold velocity speed
    convert (h.sin.neg.mul de).add (hb.mul dj) using 1
    simp only [Pi.neg_apply]
    ring
  · unfold velocity speed
    convert (((h.cos.const_mul (-k)).sub hb).mul de).add (h.sin.mul dj) using 1
    simp only [Pi.sub_apply]
    ring

theorem endpoints {φ k : ℝ} (hk : k*φ = π) (e j : ℝ → ℝ) :
    velocity k e j (-φ) = 0 ∧ velocity k e j φ = 0 ∧
    speed k e j (-φ) = k*e (-φ) ∧ speed k e j φ = k*e φ := by
  simp [velocity,speed,b,hk]

theorem pairing (φ k : ℝ) :
    test φ k (fun t => cos t*velocity k cos (fun s => -sin s) t+
      sin t*velocity k sin cos t) = -test φ k (fun t => sin (k*t)) := by
  have a : (fun t => cos t*velocity k cos (fun s => -sin s) t+
      sin t*velocity k sin cos t) = fun t => -sin (k*t) := by
    funext t
    unfold velocity
    linarith only [congrArg (sin (k*t) * ·) (sin_sq_add_cos_sq t)]
  rw [a]
  unfold test
  simp only [mul_neg,intervalIntegral.integral_neg]
  ring

/-- The first hypothesis on Q is the energy pairing, the second
is the trace test at the lower member. -/
theorem upper {φ k Q K c G : ℝ}
    (hp : 0 < φ) (hk : k*φ = π) (h : 0 < k)
    (hc : 0 < c) (hg : 0 < G) (hw : 0 < K)
    (pair : Q = -K*test φ k (fun t => sin (k*t))) (trace : c*G ≤ Q) :
    φ < π/2 := by
  rw [self hk] at pair
  by_contra! bad
  have d : k ≤ 2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hk,bad]
  have s : 0 ≤ 4-k^2 := by nlinarith only [h,d]
  linarith only [pair,trace,mul_pos hc hg,mul_nonneg hw.le (mul_nonneg s hp.le)]

theorem lower {φ r w J : ℝ} (h : 0 < φ) (h' : φ < π/2)
    (hr : 0 < r) (hw : 0 < w) (hj : w < J)
    (orth : r*w*cos (2*φ)+(r^2+J^2-w^2)*sin φ*cos φ = 0) :
    π/4 < φ := by
  by_contra! bad
  have c := cos_nonneg_of_mem_Icc (show 2*φ ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [h,pi_pos],by linarith only [bad]⟩)
  have d := cos_pos_of_mem_Ioo (show φ ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [h,pi_pos],h'⟩)
  have s := sin_pos_of_pos_of_lt_pi h (by linarith only [pi_pos,h'])
  have p : 0 < r^2+J^2-w^2 := by nlinarith only [hr,hw,hj]
  linarith only [orth,mul_nonneg (mul_pos hr hw).le c,mul_pos (mul_pos p s) d]

end Spectral.DoubleAngle
