import Spectral.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Positive maximizing densities, the contact geometry and the
strict second variation for two distinct ground minima. -/
noncomputable section
open Set Real MeasureTheory
namespace Spectral.PositiveUpper

/-- Comparison for an integrated Riccati inequality. Covers an initial
bound or a periodic trace, with no differentiability required at jumps. -/
theorem barrier {p : ℝ → ℝ} {l r R : ℝ}
    (hl : l < r) (hR : 0 ≤ R) (hp : ContinuousOn p (Icc l r))
    (edge : p l ≤ R ∨ p l ≤ p r)
    (step : ∀ x y, l ≤ x → x < y → y ≤ r →
      p y-p x ≤ ∫ t in x..y, R^2-p t^2) :
    ∀ x ∈ Icc l r, p x ≤ R := by
  intro x hx
  by_contra! he
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hp
  have max' : ∃ t ∈ Icc l r, l < t ∧ R < p t ∧ IsMaxOn p (Icc l r) t := by
    have e := he.trans_le (hm hx)
    rcases hz.1.eq_or_lt with h|h
    · subst z
      rcases edge with edge|edge
      · exact False.elim (edge.not_gt e)
      · exact ⟨r,⟨hl.le,le_rfl⟩,hl,e.trans_le edge,fun _ ht => (hm ht).trans edge⟩
    · exact ⟨z,hz,h,e,hm⟩
  obtain ⟨t,ht,htl,htR,htm⟩ := max'
  obtain ⟨d,hd,hs⟩ := Metric.continuousWithinAt_iff.mp (hp t ht)
    (p t-R) (sub_pos.mpr htR)
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt htl (sub_lt_self t hd))
  have hal := (le_max_left _ _).trans_lt ha
  have sub := Icc_subset_Icc hal.le ht.2
  have small (y : ℝ) (hy : y ∈ Icc a t) : R^2-p y^2 < 0 := by
    have d' : dist y t < d := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hy.2)]
      linarith only [(le_max_right _ _).trans_lt ha,hy.1]
    have e := hs (sub hy) d'
    rw [Real.dist_eq,abs_lt] at e
    have h : R < p y := by linarith only [e.1]
    exact sub_neg.mpr (by nlinarith only [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
      (hR.trans_lt h) hR)])
  have cv : ContinuousOn (fun y => R^2-p y^2) (Icc a t) :=
    continuousOn_const.sub ((hp.mono sub).pow 2)
  have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hat cv (continuousOn_const (c := (0 : ℝ)))
    (fun y hy => (small y (Ioc_subset_Icc_self hy)).le)
    ⟨t,right_mem_Icc.mpr hat.le,small t (right_mem_Icc.mpr hat.le)⟩
  have bound := (step a t hal.le hat ht.2).trans_lt strict
  have e := htm (show a ∈ Icc l r from ⟨hal.le,hat.le.trans ht.2⟩)
  simpa using (sub_nonneg.mpr e).trans_lt bound

/-- At a maximum of the difference of the two squared mode profiles.
The hypothesis `gram` includes the case of a multiple higher level. -/
theorem positive {z A B X Y P h K : ℝ}
    (hz : 0 < z) (ha : 0 < A) (ab : A < B) (hx : 0 < X) (f : X < Y)
    (upper : P^2 ≤ z+A*max 0 (-h))
    (gram : X*(P^2*X) ≤ Y*K)
    (curv : K-P^2*X+z*(Y-X) ≤ h*(B*Y-A*X)) :
    0 < h ∧ z*(Y-X)^2 ≤ h*(B*Y-A*X)*Y := by
  have hy := hx.trans f
  have first := mul_le_mul_of_nonneg_right curv hy.le
  have step := mul_le_mul_of_nonneg_right upper
    (mul_pos hx (sub_pos.mpr f)).le
  have hp : 0 < h := by
    by_contra! e
    rw [max_eq_right (neg_nonneg.mpr e)] at step
    have e₁ := mul_pos (add_pos_of_pos_of_nonneg hz
      (mul_nonneg ha.le (neg_nonneg.mpr e))) (sq_pos_of_pos (sub_pos.mpr f))
    have e₂ := mul_nonneg (mul_nonneg (neg_nonneg.mpr e) (sub_nonneg.mpr ab.le))
      (sq_nonneg Y)
    linarith only [first,step,gram,e₁,e₂]
  rw [max_eq_left (neg_nonpos.mpr hp.le)] at step
  exact ⟨hp,by linarith only [first,step,gram]⟩

/-- Conservation on both the free and constrained pieces, from the
spectral equations and the product identity on the contact. -/
theorem energy_deriv {u p y r : ℝ → ℝ} {z A B k x V : ℝ}
    (ha : A ≠ 0) (hb : B ≠ 0)
    (du : HasDerivAt u (p x) x) (dy : HasDerivAt y (r x) x)
    (dp : HasDerivAt p ((z-A*V)*u x) x) (dr : HasDerivAt r ((z-B*V)*y x) x)
    (graph : V = 1 ∨ y x*r x = k*u x*p x) :
    HasDerivAt (fun s => (r s^2+(B-z)*y s^2)/B-k*((p s^2+(A-z)*u s^2)/A)) 0 x := by
  have h := (((dr.pow 2).add ((dy.pow 2).const_mul (B-z))).div_const B).sub
    ((((dp.pow 2).add ((du.pow 2).const_mul (A-z))).div_const A).const_mul k)
  convert h using 1
  field_simp
  rcases graph with g|g
  · rw [g]
    ring
  · linear_combination 2*A*B*(V-1)*g

/-- Conservation fixes every turning height. -/
theorem turning {z A B k d X Y X₀ p r : ℝ}
    (ha : A ≠ 0) (hb : B ≠ 0)
    (e : Y = d+k*X) (g : r*Y = k^2*X*p)
    (h : (r+(B-z)*Y)/B-k*((p+(A-z)*X)/A) =
      ((B-z)*(d+k*X₀))/B-k*((A-z)*X₀/A)) (hk : k ≠ 0) :
    p*(B*d+k*(B-A)*X) = z*(B-A)*(X-X₀)*Y := by
  subst Y
  field_simp at h
  apply mul_left_cancel₀ hk
  linear_combination -(d+k*X)*h + A*g

theorem rising {A B d k : ℝ} (ha : 0 < A) (hab : A < B)
    (hd : 0 < d) (hk : 0 < k) :
    StrictMonoOn (fun X => (d+k*X)/(B*d+k*(B-A)*X)) (Ici (0:ℝ)) := by
  intro x hx y hy e
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hb := ha.trans hab
  have hp := sub_pos.mpr hab
  dsimp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos (mul_pos ha hd) hk) (sub_pos.mpr e)]

theorem turning_speed {A B d k z X₀ : ℝ} (ha : 0 < A) (hab : A < B)
    (hd : 0 < d) (hk : 0 < k) (hz : 0 < z) (h₀ : 0 ≤ X₀) :
    StrictMonoOn (fun X => z*(B-A)*(X-X₀)*((d+k*X)/(B*d+k*(B-A)*X))) (Ici X₀) := by
  intro X hx Y hy e
  have hX := le_trans h₀ hx
  have hY := le_trans h₀ hy
  have hb := ha.trans hab
  have hp := sub_pos.mpr hab
  have c := rising ha hab hd hk (mem_Ici.mpr hX) (mem_Ici.mpr hY) e
  have r := mul_lt_mul_of_pos_left (sub_lt_sub_right e X₀) (mul_pos hz hp)
  have nn : 0 ≤ X-X₀ := sub_nonneg.mpr hx
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos r c.le (by positivity) (by positivity)

section Shift
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A positive semidefinite symmetric form is positive on a vector
whose pairing with some test is nonzero. -/
theorem strict_form (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (symm : ∀ f g, Q f g = Q g f) (pos : ∀ f, 0 ≤ Q f f)
    {f g : E} (ne : Q f g ≠ 0) : 0 < Q f f := by
  by_contra! h
  have h' := pos ((Q g g+1) • f - (Q f g) • g)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    le_antisymm h (pos f),symm g f] at h'
  have e := mul_pos (show 0 < Q g g + 2 by linarith [pos g]) (sq_pos_of_ne_zero ne)
  linarith only [h', e]

/-- In the shift test, the two endpoint evaluations agree on the cut
derivative w. They differ on another test and give the residual of the
linearized ground equation. The higher quadratic term is c Q(w,w). -/
theorem shift_gain (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (symm : ∀ f g, Q f g = Q g f) (pos : ∀ f, 0 ≤ Q f f)
    (l r : E → ℝ) (sep : ∃ g, l g ≠ r g)
    {v w : E} {D c upper : ℝ} (nonzero : D ≠ 0) (hc : 0 < c)
    (cut : l w = r w) (res : ∀ g, Q v g-Q w g = D*(l g-r g))
    (slope : upper = c*Q w w) :
    0 < -2*upper-c*(-2*Q v v) := by
  obtain ⟨g,hg⟩ := sep
  have nn : Q (v-w) g ≠ 0 := by
    rw [map_sub,LinearMap.sub_apply,res]
    exact mul_ne_zero nonzero (sub_ne_zero.mpr hg)
  have h := strict_form Q symm pos nn
  simp only [map_sub,LinearMap.sub_apply,symm w v] at h
  have orth := res w
  rw [cut,sub_self,mul_zero] at orth
  have e : Q w w < Q v v := by linarith only [h,orth]
  rw [slope]
  linarith only [mul_lt_mul_of_pos_left e hc]

end Shift

end Spectral.PositiveUpper
