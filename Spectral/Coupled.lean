import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact cell comparison for the upper member of a coupled pair.
The variable b stands for qπ. The cell count is relaxed to a real p
so that strict comparison includes all integer numbers of cells. -/
noncomputable section
open Real Set
namespace Spectral.Coupled

def cost (a b p : ℝ) : ℝ :=
  2*p*a*(cosh (a/p)-cos (b/p))/sinh (a/p)

def gamma (a p : ℝ) : ℝ := tanh (a/(2*p))/(2*p*a)

theorem tanh_inc {x y : ℝ} (h : x < y) : tanh x < tanh y := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos x) (cosh_pos y)]
  have e := sinh_pos_iff.mpr (sub_pos.mpr h)
  rw [sinh_sub] at e
  linarith

theorem t_ratio : StrictAntiOn (fun x : ℝ => tanh x / x) (Ioi 0) := by
  simp_rw [tanh_eq_sinh_div_cosh]
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · exact ((continuous_sinh.div continuous_cosh (fun x => (cosh_pos x).ne')).continuousOn.div
      continuousOn_id (fun x hx => (show 0 < x from hx).ne'))
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    have hc := cosh_pos x
    have h := ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc.ne').div (hasDerivAt_id' x) hx.ne'
    change deriv (sinh / cosh / (fun x : ℝ => x)) x < 0
    rw [h.deriv,Pi.div_apply]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hx.ne')
    have hi := self_lt_sinh_iff.mpr (show 0 < 2*x by positivity)
    rw [sinh_two_mul] at hi
    field_simp
    nlinarith [congrArg (fun z => z*x) (cosh_sq' x)]

theorem s_ratio {x y : ℝ} (hx : 0 < x) (h : x < y) : y/sinh y < x/sinh x := by
  have hconv : StrictConvexOn ℝ (Ici 0) sinh := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici _) continuous_sinh.continuousOn
    intro z hz
    rw [interior_Ici, mem_Ioi] at hz
    simpa [Real.deriv_sinh, Real.deriv_cosh] using (sinh_pos_iff.mpr hz)
  have hy := hx.trans h
  have hs := hconv.slope_strict_mono_adjacent (left_mem_Ici) (mem_Ici.mpr hy.le) hx h
  simp only [sinh_zero, sub_zero] at hs
  rw [div_lt_div_iff₀ hx (sub_pos.mpr h)] at hs
  rw [div_lt_div_iff₀ (sinh_pos_iff.mpr hy) (sinh_pos_iff.mpr hx)]
  linarith

theorem sine_ratio {x y : ℝ} (hx : 0 < x) (h : x < y) (hy : y ≤ π) :
    sin y / y < sin x / x := by
  have hs := strictConcaveOn_sin_Icc.slope_anti_adjacent
    (left_mem_Icc.mpr pi_pos.le) (mem_Icc.mpr ⟨(hx.trans h).le,hy⟩) hx h
  simp only [sin_zero, sub_zero] at hs
  rw [div_lt_div_iff₀ (sub_pos.mpr h) hx] at hs
  rw [div_lt_div_iff₀ (hx.trans h) hx]
  linarith

theorem gamma_pos {a p : ℝ} (ha : 0 < a) (hp : 0 < p) : 0 < gamma a p := by
  have h := tanh_inc (show 0 < a/(2*p) by positivity)
  rw [tanh_zero] at h
  exact div_pos h (by positivity)

theorem gamma_anti {a p r : ℝ} (ha : 0 < a) (hp : 0 < p) (h : p < r) :
    gamma a r < gamma a p := by
  have hi := tanh_inc (div_lt_div_of_pos_left ha (show 0 < 2*p by positivity)
    (show 2*p < 2*r by linarith))
  have h₀ := tanh_inc (show 0 < a/(2*p) by positivity)
  rw [tanh_zero] at h₀
  have hr := hp.trans h
  exact (div_lt_div_of_pos_right hi (show 0 < 2*r*a by positivity)).trans
    (div_lt_div_of_pos_left h₀ (by positivity) (by nlinarith))

theorem cost_expand {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    cost a b p =
    a^2 * (tanh (a/(2*p))/(a/(2*p))) +
      b^2 * (sin (b/(2*p))/(b/(2*p)))^2 * ((a/p)/sinh (a/p)) := by
  have h₁ : a/p = 2*(a/(2*p)) := by ring
  have h₂ : b/p = 2*(b/(2*p)) := by ring
  have hs := sinh_pos_iff.mpr (show 0 < a/(2*p) by positivity)
  have hc := cosh_pos (a/(2*p))
  unfold cost
  rw [h₁,h₂,cosh_two_mul,cos_two_mul,sinh_two_mul,tanh_eq_sinh_div_cosh,cos_sq']
  field_simp
  rw [cosh_sq']
  ring


theorem cost_strict {a b p r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hbπ : b ≤ p*π) (h : p < r) : cost a b p < cost a b r := by
  have hr := hp.trans h
  have hden : 2*p < 2*r := by linarith
  have ep := div_lt_div_of_pos_left ha (show 0 < 2*p by positivity) hden
  have eq := div_lt_div_of_pos_left hb (show 0 < 2*p by positivity) hden
  have h₁ := t_ratio (show 0 < a/(2*r) by positivity)
    (show 0 < a/(2*p) by positivity) ep
  have neu : b/(2*p) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hp pi_pos]
  have tr := sine_ratio (show 0 < b/(2*r) by positivity) eq neu.le
  have h₂ : (sin (b/(2*p))/(b/(2*p)))^2 < (sin (b/(2*r))/(b/(2*r)))^2 := by
    have := sin_pos_of_pos_of_lt_pi (show 0 < b/(2*p) by positivity) neu
    exact pow_lt_pow_left₀ tr (by positivity) (by decide)
  have h₃ := s_ratio (show 0 < a/r by positivity) (div_lt_div_of_pos_left ha hp h)
  rw [cost_expand ha hb hp, cost_expand ha hb hr]
  apply add_lt_add (mul_lt_mul_of_pos_left h₁ (sq_pos_of_ne_zero ha.ne'))
  have h₄ : 0 < a/p / sinh (a/p) :=
    div_pos (by positivity) (sinh_pos_iff.mpr (by positivity))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₂
    (sq_pos_of_ne_zero hb.ne')) h₄).trans_le
      (mul_le_mul_of_nonneg_left h₃.le (by positivity))

theorem threshold_strict {a b p r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hbπ : b ≤ p*π) (h : p < r) (hs : s < cost a b p) :
    (cost a b p - s)/gamma a p < (cost a b r - s)/gamma a r := by
  have hγ := gamma_pos ha (hp.trans h)
  apply (div_lt_div_of_pos_left (sub_pos.mpr hs) hγ (gamma_anti ha hp h)).trans
  exact div_lt_div_of_pos_right (sub_lt_sub_right (cost_strict ha hb hp hbπ h) s) hγ

def traceHalf (a p P N : ℝ) : ℝ :=
  cosh (a/p) + N/(2*p*a)*sinh (a/p) -
    P/(2*p)*(sinh (a/p)/a + N/(p*a^2)*sinh (a/(2*p))^2)

theorem trace_factor {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (b P N : ℝ) :
    traceHalf a p P N - cos (b/p) =
      sinh (a/p)/(2*p*a)*(cost a b p - (P-N) - gamma a p*P*N) := by
  have e : a/p = 2*(a/(2*p)) := by ring
  have hs := sinh_pos_iff.mpr (show 0 < a/(2*p) by positivity)
  have hc := cosh_pos (a/(2*p))
  unfold traceHalf gamma cost
  rw [tanh_eq_sinh_div_cosh,e,sinh_two_mul]
  field_simp
  ring

theorem trace_criterion {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (b P N : ℝ) :
    traceHalf a p P N ≤ cos (b/p) ↔ cost a b p ≤ P - N + gamma a p * P * N := by
  have hpref : 0 < sinh (a/p)/(2*p*a) :=
    div_pos (sinh_pos_iff.mpr (by positivity)) (by positivity)
  have hm : ∀ v : ℝ, sinh (a/p)/(2*p*a)*v ≤ 0 ↔ v ≤ 0 := by
    intro v
    constructor
    · intro he
      by_contra! hv
      exact (mul_pos hpref hv).not_ge he
    · exact mul_nonpos_of_nonneg_of_nonpos hpref.le
  rw [← sub_nonpos, trace_factor ha hp b P N, hm]
  constructor <;> intro h <;> linarith

/-- Sharpness among all regular configurations, even when p is relaxed to
a real parameter. The trace condition is imposed at the qπ/p angle. -/
theorem regular_min {a b p s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hbπ : b ≤ p*π) (hs : s < cost a b p) :
    IsLeast {r : ℝ | ∃ t P N : ℝ, p ≤ t ∧ 0 < P ∧ 0 < N ∧ P-N = s ∧ P+N = r ∧
        traceHalf a t P N ≤ cos (b/t)}
      (√(s^2+4*((cost a b p-s)/gamma a p))) := by
  have hg := gamma_pos ha hp
  have hv : 0 < (cost a b p-s)/gamma a p := div_pos (sub_pos.mpr hs) hg
  constructor
  · let r := √(s^2+4*((cost a b p-s)/gamma a p))
    have he : r^2 = s^2+4*((cost a b p-s)/gamma a p) :=
      Real.sq_sqrt (by linarith [sq_nonneg s])
    have hr : |s| < r := by
      have h : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith [sq_abs s]
    rw [abs_lt] at hr
    refine ⟨p,(r+s)/2,(r-s)/2,le_rfl,by linarith,by linarith,by ring,?_,?_⟩
    · change _ = r; ring
    · rw [trace_criterion ha hp]
      have hN : (cost a b p-s)/gamma a p = (r+s)/2*((r-s)/2) := by linarith only [he]
      rw [div_eq_iff hg.ne'] at hN
      linarith only [hN]
  · rintro _ ⟨t,P,N,ht,hP,hN,rfl,rfl,htr⟩
    have ht₀ := hp.trans_le ht
    have hv' : (cost a b p-(P-N))/gamma a p ≤ P*N := by
      have hcomp : (cost a b p-(P-N))/gamma a p ≤
          (cost a b t-(P-N))/gamma a t := by
        rcases ht.eq_or_lt with e|h
        · rw [e]
        · exact (threshold_strict ha hb hp hbπ h hs).le
      refine hcomp.trans ((div_le_iff₀ (gamma_pos ha ht₀)).mpr ?_)
      rw [trace_criterion ha ht₀] at htr
      linarith only [htr]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hv']⟩

end Spectral.Coupled
