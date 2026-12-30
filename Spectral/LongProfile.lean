import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The peak problem and the cut in the long interval.
The speed in the square identity may be any continuous function
on the range of the path. In the application it is the square root
of the difference between the energy and the potential. -/
open Real Set intervalIntegral
open MeasureTheory (volume)
noncomputable section

namespace Spectral.LongProfile

def energy (l m : ℝ) (f v : ℝ → ℝ) (x : ℝ) :=
  v x ^ 2 + (m-l) * f x ^ 2 + l * (f x ^ 2 * log (f x ^ 2))

theorem energy_deriv {l m x : ℝ} {f v : ℝ → ℝ} (hf : HasDerivAt f (v x) x)
    (hv : HasDerivAt v (-(m+l*log (f x ^ 2))*f x) x) (hp : 0 < f x) :
    HasDerivAt (energy l m f v) 0 x := by
  have h := hf.fun_pow 2
  have e := (((hv.fun_pow 2).fun_add (h.const_mul (m-l))).fun_add
    ((h.fun_mul (h.log (by exact pow_ne_zero 2 hp.ne'))).const_mul l))
  convert e using 1
  push_cast
  field_simp
  ring

theorem energy_const {l m a b : ℝ} {f v : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ uIcc a b, HasDerivAt v (-(m+l*log (f x ^ 2))*f x) x)
    (hp : ∀ x ∈ uIcc a b, 0 < f x) :
    energy l m f v b = energy l m f v a := by
  have h := integral_eq_sub_of_hasDerivAt (f':=fun _ : ℝ => (0:ℝ))
    (fun x hx => energy_deriv (hf x hx) (hv x hx) (hp x hx))
    (intervalIntegrable_const (a:=a) (b:=b))
  apply sub_eq_zero.mp
  simpa using h.symm

theorem dilation {R K E l c : ℝ} (h : 2*E-l=K^2*R)
    (he : c^2*R = 2*E-l) (hr : 0 < R) (hc : c ≤ 0) (hk : 0 < K) :
    c = -K := by
  have hs := mul_right_cancel₀ hr.ne' (he.trans h)
  nlinarith

theorem root_unique {I : ℝ → ℝ} {x y k : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hi : AntitoneOn I (Ioi 0))
    (fx : x = k^2 * I x) (fy : y = k^2 * I y) : x = y := by
  have h : ∀ a b : ℝ, 0 < a → 0 < b → a < b →
      a = k^2 * I a → b = k^2 * I b → False := by
    intro a b pa pb ab fa fb
    exact ab.not_ge (fb.trans_le <|
      (mul_le_mul_of_nonneg_left (hi pa pb ab.le) (sq_nonneg k)).trans_eq fa.symm)
  exact le_antisymm (le_of_not_gt fun hyx => h y x hy hx hyx fy fx)
    (le_of_not_gt fun hxy => h x y hx hy hxy fx fy)

theorem cap_min {k R r : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hr : 0 < r) (h : π^2 = 2*k^2*r^3) :
    3*k*r/2 ≤ k*R + π^2/(4*k*R^2) ∧
      (3*k*r/2 = k*R + π^2/(4*k*R^2) ↔ R = r) := by
  have e : k*R + π^2/(4*k*R^2) - 3*k*r/2 =
      k*(R-r)^2*(2*R+r)/(2*R^2) := by
    rw [h]
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [e]
    positivity
  · constructor
    · intro he
      by_contra hn
      have hd := sub_ne_zero.mpr hn
      have hp : 0 < k*(R-r)^2*(2*R+r)/(2*R^2) := by positivity
      linarith
    · intro he
      rw [he] at e ⊢
      simp at e
      linarith

theorem square {a b : ℝ} {f v g : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (v x) x)
    (hv : ContinuousOn v (uIcc a b))
    (hg : ContinuousOn g (f '' (uIcc a b))) :
    (∫ x in a..b, (v x ^ 2 + g (f x) ^ 2)) =
      (∫ x in a..b, (v x + g (f x)) ^ 2) + 2*(∫ y in f b..f a, g y) := by
  have cf : ContinuousOn f (uIcc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cg := hg.comp cf (mapsTo_image f _)
  have hi := integral_comp_mul_deriv' hf hv hg
  have hc := (hv.add cg).pow 2
  have hd : ContinuousOn (fun x => 2*((g ∘ f) x * v x)) (uIcc a b) :=
    continuousOn_const.mul (cg.mul hv)
  rw [integral_symm (a:=f a) (b:=f b),← hi,mul_neg,← integral_const_mul,
    ← sub_eq_add_neg]
  erw [← integral_sub hc.intervalIntegrable hd.intervalIntegrable]
  apply integral_congr
  intro x _
  simp only [Function.comp_apply]
  ring

theorem gaussian {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    1-log (1/c) ≤ c*x-log x := by
  have h := log_le_sub_one_of_pos (mul_pos hc hx)
  rw [log_mul hc.ne' hx.ne'] at h
  rw [one_div,log_inv]
  linarith

/-- On a segment rescaled to K = 1 the admissible slope is at most
the reciprocal of the remaining distance to the comparison pole. -/
theorem reciprocal {B x : ℝ} (hx : x < B) :
    HasDerivAt (fun y => -(B-y) + 2*log (B-y) + (B-y)⁻¹)
      ((1-(B-x)⁻¹)^2) x := by
  have hx' : B-x ≠ 0 := (sub_pos.mpr hx).ne'
  have h : HasDerivAt (fun t : ℝ => B-t) (-1) x := (hasDerivAt_id' x).const_sub B
  convert (h.fun_neg.fun_add ((h.log hx').const_mul 2)).fun_add (h.fun_inv hx') using 1
  field_simp
  ring

theorem move {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) {h : ℝ → ℝ}
    (hc : ContinuousOn h (uIcc 0 (v⁻¹-1)))
    (he : ∀ x ∈ Icc 0 (v⁻¹-1), h x ≤ (v⁻¹-x)⁻¹) :
    v⁻¹-v+2*log v ≤ ∫ x in (0:ℝ)..(v⁻¹-1), (h x-1)^2 := by
  have hb : 0 ≤ v⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ hv |>.mpr hu)
  have hp : ∀ x ∈ uIcc 0 (v⁻¹-1), x < v⁻¹ := by
    rw [uIcc_of_le hb]
    intro x hx
    linarith only [hx.2]
  have cd : ContinuousOn (fun x => (v⁻¹-x)⁻¹) (uIcc 0 (v⁻¹-1)) :=
    (continuousOn_const.sub (continuousOn_id' _)).inv₀ (fun x hx => (sub_pos.mpr (hp x hx)).ne')
  have hi := ((continuousOn_const (c:=1) |>.sub cd).pow 2).intervalIntegrable (μ:=volume)
  have hj := ((hc.sub (continuousOn_const (c:=1))).pow 2).intervalIntegrable (μ:=volume)
  have hs := integral_eq_sub_of_hasDerivAt (fun x hx => reciprocal (hp x hx)) hi
  rw [sub_sub_cancel,sub_zero,log_one,log_inv,inv_one,inv_inv] at hs
  have hh := integral_mono_on hb hi hj (by
    intro x hx
    have hab : (v⁻¹-x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx.2])
    have ha := he x hx
    change (1-(v⁻¹-x)⁻¹)^2 ≤ (h x-1)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)])
  exact le_trans (le_of_eq (by rw [hs]; ring)) hh

theorem cut {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    2*log (v*z)-v ≤ -2*z+v*z^2+v⁻¹-v+2*log v+2*log z := by
  rw [Real.log_mul hv.ne' hz.ne']
  have h : 0 ≤ v*(z-v⁻¹)^2 := by positivity
  have he : v*(z-v⁻¹)^2 = v*z^2-2*z+v⁻¹ := by field_simp; ring
  linarith

/-- The local entropy remainder controls a distance between square roots.
Here b represents K times q times (2-q). -/
theorem entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b)^2 ≤ b-a+a*log (a/b) := by
  have pa := Real.sqrt_pos_of_pos ha
  have pb := Real.sqrt_pos_of_pos hb
  have h := log_le_sub_one_of_pos (div_pos pb pa)
  rw [log_div pb.ne' pa.ne',log_sqrt hb.le,log_sqrt ha.le] at h
  rw [log_div ha.ne' hb.ne']
  have he : a*(√b/√a) = √a*√b := by
    rw [← mul_div_assoc,div_eq_iff pa.ne']
    nlinarith [congrArg (fun x : ℝ => x*√b) (sq_sqrt ha.le)]
  nlinarith only [mul_le_mul_of_nonneg_left h ha.le,he,sq_sqrt ha.le,sq_sqrt hb.le]

theorem transfer {K q a b g : ℝ} (hk : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (h : b = K*q*(2-q)) :
    (g-K*(1-q))^2/K + (√a-√b)^2 + a*(1+log b) ≤
      (g-K)^2/K + 2*g*q + a*log a := by
  have hs := entropy ha hb
  rw [log_div ha.ne' hb.ne'] at hs
  have he : (g-K*(1-q))^2/K + b = (g-K)^2/K + 2*g*q := by
    rw [h]
    field_simp
    ring
  linarith only [hs,he]

theorem cut_and_move {v z : ℝ} (hv : 0 < v) (hu : v ≤ 1) (hz : 0 < z)
    {h : ℝ → ℝ} (hc : ContinuousOn h (uIcc 0 (v⁻¹-1)))
    (he : ∀ x ∈ Icc 0 (v⁻¹-1), h x ≤ (v⁻¹-x)⁻¹) :
    2*log (v*z)-v ≤ -2*z+v*z^2+2*log z + ∫ x in (0:ℝ)..(v⁻¹-1), (h x-1)^2 := by
  linarith only [move hv hu hc he,cut hv hz]

end Spectral.LongProfile
