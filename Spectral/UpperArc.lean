import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Arc energy at the positive grid. The first identity starts with
the second partials after the free interpolation has been evaluated.
The final result uses a uniform lower bound for the two-arc scalar
product and the multiplier conditions for nonnegative masses. -/

noncomputable section
namespace Spectral.UpperArc

theorem phase_reduction (z c s u v : ℝ) (hz : 0 < z) (hc : c ≠ 0)
    (hs : s^2 = 1-c^2) :
    ((1-c)/z^3-(1+c)*z)*u^2 - (1+c)*z*(2*u*v+v^2)
      - (s*((1+z^2)*u+z^2*v)/(2*z^2))^2/(c/(2*z)) =
      -((1-c+(1+c)*z^2)*u+(1+c)*z^2*v)^2/(2*c*z^3) := by
  field_simp
  rw [hs]
  ring

theorem slope_coordinate (z c a n x y t : ℝ) (ha : 0 < a)
    (ht : t*z = n*a*(1-c+(1+c)*z^2)) :
    (1-c+(1+c)*z^2)*(a*x/2)+(1+c)*z^2*(t*y/(2*a)) =
    (1-c+(1+c)*z^2)/2*(a*x+n*z*(1+c)*y) := by
  field_simp
  linarith only [congrArg (fun b => (1+c)*z*y*b) ht]

theorem independent_directions {a n z c d x y : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hz : 0 < z) (hc : d < c)
    (h : a*x+n*z*(1+c)*y = 0) (g : a*x+n*z*(1+d)*y = 0) :
    x = 0 ∧ y = 0 := by
  have hp : 0 < n*z*(c-d) := mul_pos (by positivity) (sub_pos.mpr hc)
  have hy : y = 0 := (mul_eq_zero.mp
    (show n*z*(c-d)*y = 0 by linarith only [h,g])).resolve_left hp.ne'
  rw [hy,mul_zero,add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_left ha.ne',hy⟩

theorem strict_second_variation {a n z c d b e x y : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hz : 0 < z) (hc : d < c)
    (hb : 0 < b) (he : 0 < e) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < b*(a*x+n*z*(1+c)*y)^2 + e*(a*x+n*z*(1+d)*y)^2 := by
  by_cases h : a*x+n*z*(1+c)*y = 0
  · have g : a*x+n*z*(1+d)*y ≠ 0 := by
      intro h'
      obtain ⟨hx,hy⟩ := independent_directions ha hn hz hc h h'
      exact hxy.elim (fun h₁ => h₁ hx) (fun h₂ => h₂ hy)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos he (sq_pos_of_ne_zero g))
  · exact add_pos_of_pos_of_nonneg (mul_pos hb (sq_pos_of_ne_zero h)) (by positivity)

theorem equal_arcs {x y m n p q r s k b : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p = q)
    (hr : b ≤ r) (hs : b ≤ s) (hu : m*(r-b) = 0) (hv : n*(s-b) = 0)
    (hmono : k*((x-y)^2+(m-n)^2) ≤ (p-q)*(x-y)+(r-s)*(m-n)) :
    x = y ∧ m = n := by
  have hnon : (p-q)*(x-y)+(r-s)*(m-n) ≤ 0 := by
    rw [hp,sub_self,zero_mul,zero_add]
    linarith only [hu,hv,mul_nonneg hm (sub_nonneg.mpr hs),
      mul_nonneg hn (sub_nonneg.mpr hr)]
  have hb : (x-y)^2+(m-n)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (hmono.trans hnon) hk
  constructor <;> nlinarith only [hb,sq_nonneg (x-y),sq_nonneg (m-n)]

open Set

/-- Growth along one segment. Each analytic continuation is evaluated
on the entire segment, irrespective of where the support changes. -/
theorem branch_bound {f : ℝ → ℝ} {k : ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, k ≤ deriv f t)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    k*(y-x) ≤ f y-f x := by
  exact (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv hf.continuousOn
    (hf.mono interior_subset) (by rwa [interior_Icc]) x hx y hy hxy

/-- A single crossing suffices for the estimate. No condition on
the number of zeros of the switching function is necessary. -/
theorem joined_growth {f g h : ℝ → ℝ} {k : ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 1))
    (hg : DifferentiableOn ℝ g (Icc 0 1))
    (df : ∀ t ∈ Ioo (0:ℝ) 1, k ≤ deriv f t)
    (dg : ∀ t ∈ Ioo (0:ℝ) 1, k ≤ deriv g t)
    (hh : ContinuousOn h (Icc 0 1)) (same : ∀ t ∈ Icc (0:ℝ) 1, h t = 0 → f t = g t) :
    k ≤ (if 0 ≤ h 1 then f 1 else g 1) - (if 0 ≤ h 0 then f 0 else g 0) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  by_cases e : 0 ≤ h 1 <;> by_cases d : 0 ≤ h 0 <;> simp only [e,d,if_true,if_false]
  · simpa using branch_bound hf df h₀ h₁ zero_le_one
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hh
      (show 0 ∈ Icc (h 0) (h 1) from ⟨(not_le.mp d).le,e⟩)
    linarith only [branch_bound hg dg h₀ ht ht.1, branch_bound hf df ht h₁ ht.2,
      same t ht he]
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hh
      (show 0 ∈ Icc (h 1) (h 0) from ⟨(not_le.mp e).le,d⟩)
    linarith only [branch_bound hf df h₀ ht ht.1, branch_bound hg dg ht h₁ ht.2,
      same t ht he]
  · simpa using branch_bound hg dg h₀ h₁ zero_le_one

theorem equal_arcs_from_derivatives {f g h : ℝ → ℝ} {x y m n p q r s k b : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p = q)
    (hr : b ≤ r) (hs : b ≤ s) (hu : m*(r-b) = 0) (hv : n*(s-b) = 0)
    (hf : DifferentiableOn ℝ f (Icc 0 1))
    (hg : DifferentiableOn ℝ g (Icc 0 1))
    (df : ∀ t ∈ Ioo (0:ℝ) 1, k*((x-y)^2+(m-n)^2) ≤ deriv f t)
    (dg : ∀ t ∈ Ioo (0:ℝ) 1, k*((x-y)^2+(m-n)^2) ≤ deriv g t)
    (hh : ContinuousOn h (Icc 0 1)) (same : ∀ t ∈ Icc (0:ℝ) 1, h t = 0 → f t = g t)
    (e₁ : (if 0 ≤ h 1 then f 1 else g 1) = p*(x-y)+r*(m-n))
    (e₀ : (if 0 ≤ h 0 then f 0 else g 0) = q*(x-y)+s*(m-n)) :
    x = y ∧ m = n := by
  apply equal_arcs hk hm hn hp hr hs hu hv
  have hbound := joined_growth hf hg df dg hh same
  rw [e₀,e₁] at hbound
  linarith only [hbound]

end Spectral.UpperArc
