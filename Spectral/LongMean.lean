import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The long Neumann half interval. The exponent q is conjugate to the
norm exponent. The first integral holds at zeros of the weight as well. -/
open Real Set intervalIntegral
open MeasureTheory (volume)
noncomputable section

namespace Spectral.LongMean

def F (T : ℝ) (u y : ℝ → ℝ) (t : ℝ) := T*y t^2-u t^2
def dual (q x : ℝ) := |x| ^ (q-2) * x
def flux (T A q : ℝ) (u y v z : ℝ → ℝ) (t : ℝ) :=
  z t^2-v t^2 + (u t^2-y t^2) + A/q * |F T u y t| ^ q

theorem graph_pair (q x : ℝ) (hq : 1 < q) :
    dual q x * x = |x| ^ q := by
  unfold dual
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (by linarith : q ≠ 0)]
  rw [mul_assoc,← sq,← sq_abs x,← Real.rpow_natCast,← Real.rpow_add (abs_pos.mpr hx)]
  norm_num

theorem graph_deriv {q a t : ℝ} {f : ℝ → ℝ} (hq : 1 < q) (hf : HasDerivAt f a t) :
    HasDerivAt (fun x => |f x| ^ q) (q * dual q (f t) * a) t := by
  convert (hasDerivAt_abs_rpow (f t) hq).comp t hf using 1
  unfold dual
  ring

theorem flux_deriv {T A q t : ℝ} {u y v z : ℝ → ℝ} (hq : 1 < q)
    (hu : HasDerivAt u (v t) t) (hy : HasDerivAt y (z t) t)
    (hv : HasDerivAt v ((1-A*dual q (F T u y t))*u t) t)
    (hz : HasDerivAt z ((1-T*A*dual q (F T u y t))*y t) t) :
    HasDerivAt (flux T A q u y v z) 0 t := by
  have hF : HasDerivAt (F T u y) (2*(T*y t*z t-u t*v t)) t := by
    convert ((hy.fun_pow 2).const_mul T).fun_sub (hu.fun_pow 2) using 1
    push_cast
    ring
  have h := (((hz.fun_pow 2).fun_sub (hv.fun_pow 2)).fun_add
    ((hu.fun_pow 2).fun_sub (hy.fun_pow 2))).fun_add
      ((graph_deriv hq hF).const_mul (A/q))
  have hq0 : 0 < q := by linarith
  convert h using 1
  push_cast
  field_simp
  ring

theorem flux_const {T A q a b : ℝ} {u y v z : ℝ → ℝ} (hq : 1 < q)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (v t) t)
    (hy : ∀ t ∈ uIcc a b, HasDerivAt y (z t) t)
    (hv : ∀ t ∈ uIcc a b, HasDerivAt v ((1-A*dual q (F T u y t))*u t) t)
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z ((1-T*A*dual q (F T u y t))*y t) t) :
    flux T A q u y v z b = flux T A q u y v z a := by
  have h := integral_eq_sub_of_hasDerivAt (f':=fun _ : ℝ => (0:ℝ))
    (fun t ht => flux_deriv hq (hu t ht) (hy t ht) (hv t ht) (hz t ht))
    (intervalIntegrable_const (a:=a) (b:=b))
  apply sub_eq_zero.mp
  simpa using h.symm

theorem source {T A q t J : ℝ} {u y v z : ℝ → ℝ} (hq : 1 < q)
    (hu : HasDerivAt u (v t) t) (hy : HasDerivAt y (z t) t)
    (hv : HasDerivAt v ((1-A*dual q (F T u y t))*u t) t)
    (hz : HasDerivAt z ((1-T*A*dual q (F T u y t))*y t) t)
    (hJ : flux T A q u y v z t = 2*J) :
    HasDerivAt (fun x => 2*(u x*v x-y x*z x))
      (4*(u t^2-y t^2)-4*J+2*A*(1+1/q)*|F T u y t| ^ q) t := by
  have hg := graph_pair q (F T u y t) hq
  change _ * (T*y t^2-u t^2) = _ at hg
  unfold flux at hJ
  convert (((hu.fun_mul hv).fun_sub (hy.fun_mul hz)).const_mul 2) using 1
  rw [div_eq_mul_inv] at hJ
  rw [one_div]
  linarith only [hJ, congrArg (fun x : ℝ => A*x) hg]

/-- If -f''+4 f=g and both end derivatives vanish, then
the constant mode alone contributes the displayed lower bound. -/
theorem kernel_floor {H : ℝ} {f v g : ℝ → ℝ} (hH : 0 < H)
    (hf : ∀ x ∈ uIcc 0 H, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ uIcc 0 H, HasDerivAt v (4*f x-g x) x)
    (hg : ContinuousOn g (uIcc 0 H)) (hl : v 0 = 0) (hr : v H = 0) :
    (∫ t in (0:ℝ)..H, g t)^2/(4*H) ≤ ∫ t in (0:ℝ)..H, f t*g t := by
  have cf : ContinuousOn f (uIcc 0 H) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (uIcc 0 H) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have c4 : ContinuousOn (fun x => 4*f x) (uIcc 0 H) := continuousOn_const.mul cf
  have ci : IntervalIntegrable (fun t => 4*f t-g t) volume 0 H :=
    (c4.sub hg).intervalIntegrable
  have ht := integral_eq_sub_of_hasDerivAt hv ci
  rw [integral_sub c4.intervalIntegrable hg.intervalIntegrable,integral_const_mul,
    hr,hl,sub_self,sub_eq_zero] at ht
  have hi := integral_mul_deriv_eq_deriv_mul hf hv cv.intervalIntegrable ci
  simp only [hr,hl,mul_zero,sub_zero,zero_sub] at hi
  have hf2 := (cf.mul c4).intervalIntegrable (μ:=volume)
  have hfg := (cf.mul hg).intervalIntegrable (μ:=volume)
  simp_rw [mul_sub] at hi
  rw [integral_sub hf2 hfg] at hi
  have hpos := integral_nonneg (μ:=volume) hH.le
    (fun x _ => mul_self_nonneg (v x))
  let m := (∫ t in (0:ℝ)..H, f t) / H
  have hm : m * H = ∫ t in (0:ℝ)..H, f t := div_mul_cancel₀ _ hH.ne'
  have cm : ContinuousOn (fun t => (8*m)*f t) (uIcc 0 H) := continuousOn_const.mul cf
  have cst : IntervalIntegrable (fun _ : ℝ => 4*m^2) volume 0 H :=
    intervalIntegrable_const
  have hvar := integral_nonneg (μ:=volume) (f:=fun t => f t*(4*f t)-(8*m)*f t+4*m^2)
    hH.le (fun x _ => by nlinarith [sq_nonneg (f x-m)])
  rw [integral_add (hf2.sub cm.intervalIntegrable) cst,
    integral_sub hf2 cm.intervalIntegrable,integral_const_mul,integral_const,sub_zero,
    smul_eq_mul,← hm] at hvar
  rw [← ht,← hm]
  calc
    _ = 4*m^2*H := by field_simp
    _ ≤ _ := by linarith only [hi,hpos,hvar]

theorem angular {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    1/(x+s)-1 ≤ 1/(x^2+x+s) := by
  have he : 0 ≤ x^3+2*x*s+x^2*s+s^2 := by positivity
  field_simp
  linarith only [he]

theorem trial_improves {r : ℝ} (hr : 0 < r) : 4*(1+r)*exp (-r) < 4 := by
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [Real.add_one_lt_exp hr.ne']


/-- Scalar interpolation after applying the one-dimensional endpoint
evaluation bound with the derivative-to-value norm ratio t. -/
theorem ground {H t p : ℝ} (hH : 0 < H) (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (√(min p (H^2))/2) ^ (1/p) ≤ (1+t^2)/(H⁻¹+2*t) ^ (1/p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h₁ : √(min p (H^2)) ≤ H := Real.sqrt_le_iff.mpr ⟨hH.le,min_le_right _ _⟩
  have h₂ : √(min p (H^2)) ≤ √p := Real.sqrt_le_sqrt (min_le_left _ _)
  have hh : √(min p (H^2))/2 * (H⁻¹+2*t) ≤ (1+t^2)^p := by
    have h := mul_le_mul_of_nonneg_right h₁ (inv_pos.mpr hH).le
    rw [mul_inv_cancel₀ hH.ne'] at h
    apply le_trans _ (one_add_mul_self_le_rpow_one_add (s:=t^2) (by nlinarith) hp)
    have hsq := sq_nonneg (1-√p*t)
    rw [sub_sq,mul_pow,Real.sq_sqrt hp0.le] at hsq
    linarith only [h,hsq,mul_le_mul_of_nonneg_right h₂ ht,
      mul_nonneg hp0.le (sq_nonneg t)]
  rw [le_div_iff₀ (by positivity),one_div,← Real.mul_rpow (by positivity) (by positivity)]
  have h := Real.rpow_le_rpow (by positivity) hh (inv_pos.mpr hp0).le
  rwa [Real.rpow_rpow_inv (by positivity) hp0.ne'] at h

/-- Equality in the limiting mean-square comparison. -/
theorem variance {R E K z : ℝ} (hk : 0 ≤ K) (he : E ≤ K^2) (hr : K-z ≤ R) :
    E-2*K*R+K^2 ≤ 2*K*z := by
  linarith only [he, mul_le_mul_of_nonneg_left hr hk]

theorem scale {m p R : ℝ} (hm : 0 ≤ m) (hp : 0 < p) (hr : 0 < R)
    (h : min (√p) ((1+m) ^ ((1:ℝ)/3)) ≤ R) :
    m/R^2 ≤ m/p + (1+m) ^ ((1:ℝ)/3) := by
  let u := (1+m) ^ ((1:ℝ)/3)
  have hu : 0 < u := by unfold u; positivity
  have he : u^3 = 1+m := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rcases min_le_iff.mp h with hs|hs
  · have q := (Real.sqrt_le_iff.mp hs).2
    exact (div_le_div_of_nonneg_left hm hp q).trans (le_add_of_nonneg_right hu.le)
  · have v : m / R^2 ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hs 2) hu.le
      linarith only [he,ha]
    exact v.trans (le_add_of_nonneg_left (div_nonneg hm hp.le))

end Spectral.LongMean
