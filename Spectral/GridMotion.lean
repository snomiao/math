import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed cell at a minimal gap and the central negative mass of the
other stationary branch as the exponent decreases to one. -/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace Spectral.GridMotion

/-- The free transfer from a negative contact to a positive endpoint. -/
theorem free_transfer {s X D l b : ℝ} (_hs : 0 < s) (hX : 0 < X) (hD : 0 < D)
    (hl : 1 < l) (hb : b^2 < 1) (hDs : D^2 = s + X^2)
    (hm : 1-X^2 = X*D*(l+b^2/l) + (s+1+X^2)*b^2) :
    (1-b^2)*(s+1+X^2) < (X+l*D)^2 := by
  have h : 0 < (l^2-1)*D^2 + X*D*(l-b^2/l) := by
    have lp : 0 < l := by linarith
    have ll : 1 < l^2 := by nlinarith
    have : 0 < l-b^2/l := sub_pos.mpr
      ((div_lt_iff₀ lp).mpr (by nlinarith))
    exact add_pos (mul_pos (sub_pos.mpr ll) (by positivity)) (by positivity)
  linarith only [h,hm,hDs]

/-- At a critical cell this gives strict positivity of the margin above one. -/
theorem margin {s X D l b r a U : ℝ} (hs : 0 < s) (hX : 0 < X) (hD : 0 < D)
    (hl : 1 < l) (hb : b^2 < 1) (hDs : D^2 = s + X^2)
    (hm : 1-X^2 = X*D*(l+b^2/l) + (s+1+X^2)*b^2)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : a ≤ X^2)
    (hU : U = (X+l*D)^2 / ((1-b^2)*(s+1)) - r*a/(s+1)) : 1 < U := by
  have h := free_transfer hs hX hD hl hb hDs hm
  have hi : 1+r*a/(s+1) ≤ (s+1+X^2)/(s+1) := by
    have : r*a ≤ X^2 := (mul_le_mul_of_nonneg_left ha hr).trans
      (mul_le_of_le_one_left (sq_nonneg X) hr1)
    field_simp
    linarith
  rw [hU, lt_sub_iff_add_lt]
  apply hi.trans_lt
  rw [← div_div, div_lt_div_iff_of_pos_right (by positivity : 0 < s+1)]
  exact (lt_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)

theorem drift {r M d : ℝ} (hr : 0 < r) (h : 1 < M+r) (hd : 0 < d) :
    ((1+M)/(2*(M+r))-1)/d < 0 := by
  have hp : 0 < M+r := by linarith
  exact div_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_one (by positivity)).mpr
    (by linarith))) hd

/-- Positive powers, set to zero outside the negative interval. -/
def height (e z : ℝ) : ℝ := if 0 < z then exp (log z / e) else 0

theorem height_limit {f : ℝ → ℝ} {d : ℝ}
    (h : Tendsto (fun e => (f e-1)/e) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun e => height e (f e)) (𝓝[>] 0) (𝓝 (exp d)) := by
  have u : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hh := (h.mul u).add_const 1
    simp only [mul_zero,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have hp : 0 < e := he
    field_simp
    ring
  have hf := t.eventually (lt_mem_nhds zero_lt_one)
  have lo := h.div t one_ne_zero
  rw [div_one] at lo
  have s : Tendsto (fun e => log (f e)/e) (𝓝[>] 0) (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo h ?_ ?_
    · filter_upwards [hf,self_mem_nhdsWithin] with e fe he
      have hp : 0 < e := he
      have eq := log_le_sub_one_of_pos (inv_pos.mpr fe)
      rw [log_inv] at eq
      rw [Pi.div_apply,div_right_comm]
      apply div_le_div_of_nonneg_right _ hp.le
      field_simp
      field_simp at eq
      linarith
    · filter_upwards [hf,self_mem_nhdsWithin] with e fe he
      exact div_le_div_of_nonneg_right (log_le_sub_one_of_pos fe) (le_of_lt he)
  apply s.rexp.congr'
  filter_upwards [hf] with e he
  simp only [height,if_pos he]

theorem height_bound {e z c x : ℝ} (he : 0 < e) (hz : z ≤ 1-e*c*x^2) :
    ‖height e z‖ ≤ exp (-c*x^2) := by
  unfold height
  split
  next h =>
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact (div_le_iff₀ he).mpr (by linarith only [hz,log_le_sub_one_of_pos h])
  next =>
    rw [norm_zero]
    exact (Real.exp_pos _).le

/-- A quadratic upper bound and a pointwise second-order profile
suffice. No lower bound outside the negative region is needed. -/
theorem gaussian {f : ℝ → ℝ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ e in 𝓝[>] 0, AEStronglyMeasurable (fun t => height e (f e t)) volume)
    (hu : ∀ᶠ e in 𝓝[>] 0, ∀ t : ℝ, f e t ≤ 1-e*c*t^2)
    (hl : ∀ t : ℝ, Tendsto (fun e => (f e t-1)/e) (𝓝[>] 0) (𝓝 (-b*t^2))) :
    Tendsto (fun e => ∫ t : ℝ, height e (f e t)) (𝓝[>] 0) (𝓝 √(π/b)) := by
  rw [← integral_gaussian]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => exp (-c*x^2))
    hm _ (integrable_exp_neg_mul_sq hc)
  · exact Eventually.of_forall fun t => height_limit (hl t)
  · filter_upwards [hu,self_mem_nhdsWithin] with e h he
    exact Eventually.of_forall fun t => height_bound he (h t)

/-- Use distance in units of the predicted Gaussian width. The height
at the midpoint contributes the exponential of its first correction. -/
theorem mass {g : ℝ → ℝ → ℝ} {h w : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ e in 𝓝[>] 0, 0 < w e)
    (hh : Tendsto (fun e => (h e-1)/e) (𝓝[>] 0) (𝓝 d))
    (hm : ∀ᶠ e in 𝓝[>] 0,
      AEStronglyMeasurable (fun t => height e (g e (w e*t))) volume)
    (hu : ∀ᶠ e in 𝓝[>] 0, ∀ t : ℝ, g e (w e*t) ≤ 1-e*c*t^2)
    (hl : ∀ t : ℝ, Tendsto (fun e => (g e (w e*t)-1)/e) (𝓝[>] 0) (𝓝 (-t^2))) :
    Tendsto (fun e => height e (h e) * ((∫ x : ℝ, height e (g e x)) / w e))
      (𝓝[>] 0) (𝓝 (exp d * √π)) := by
  have lim := gaussian (b:=1) (f:=fun e t => g e (w e*t)) hc hm hu (by simpa using hl)
  rw [div_one] at lim
  refine ((height_limit hh).mul lim).congr' ?_
  filter_upwards [hw] with e he
  rw [Measure.integral_comp_mul_left (fun x => height e (g e x)) (w e),
    abs_of_pos (inv_pos.mpr he), smul_eq_mul, div_eq_inv_mul]

/-- A negative direction of the joint Hessian survives the
minimization in the ratio when the ratio curvature is positive. -/
theorem reduced_curvature {a b c x y : ℝ} (ha : 0 < a)
    (hn : a*x^2 + 2*b*x*y + c*y^2 < 0) : c - b^2/a < 0 := by
  have h : a*c < b^2 := by
    by_contra! he
    have h₁ := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg y)
    have h₂ := mul_neg_of_pos_of_neg ha hn
    linarith only [h₁,h₂,sq_nonneg (a*x+b*y)]
  exact sub_neg.mpr ((lt_div_iff₀ ha).mpr (by linarith))

/-- Matching the logarithmic derivative removes the large linear
and logarithmic terms in the quotient of the gaps. -/
theorem slope {d k L S S₀ B I e : ℝ} (hd : 0 < d) :
    (k*(L+S-I*B*e)-(L+S₀))/d =
    ((k-1)/d)*(L-1) + (k*(1+S)-1-S₀)/d + (3/2)*(-2*k*I*B/(3*d))*e := by
  field_simp
  ring

end Spectral.GridMotion
