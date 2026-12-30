import Spectral.Attractive
import Spectral.FullMean
import Spectral.Regularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Selection of one site at second order. The input is a general
probability on the unit interval. The increasing primitive uses
the left-continuous representative, which also covers endpoint atoms. -/
noncomputable section
open Set Real MeasureTheory Filter Spectral.Attractive
namespace Spectral.HighMean

abbrev J := (volume : Measure ℝ).restrict (Ioc 0 1)

def jump (x : I) (t : ℝ) := (Ioi (x:ℝ)).indicator (fun _ => (1:ℝ)) t
def point (g : I → ℝ) (x : I) (t : ℝ) := jump x t-t-g x
def average (x : I) : ℝ := 1/2-x.val

private theorem window (x : I) :
    Ioi (x:ℝ) ∩ Ioc 0 1 = Ioc (x:ℝ) 1 := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lt_of_le_of_lt x.2.1 h.1,h.2⟩⟩

private theorem jump_int (x : I) : Integrable (jump x) J :=
  (integrable_const _).indicator measurableSet_Ioi

private theorem jump_area (x : I) : (∫ t, jump x t ∂J) = 1-x.val := by
  unfold jump J
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    window,setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr x.property.2)]
  simp

private theorem jump_first (x : I) :
    (∫ t, (Ioi x.val).indicator (fun z => z) t ∂J) = (1-x.val^2)/2 := by
  unfold J
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    window,← intervalIntegral.integral_of_le x.property.2,integral_id]
  ring

private theorem int_t : Integrable (fun t => t) J := continuous_id'.integrableOn_Ioc

theorem point_mean (x : I) : (∫ t, point 0 x t ∂J) = average x := by
  simp only [point,Pi.zero_apply,sub_zero]
  rw [integral_sub (jump_int x) int_t,jump_area]
  unfold J average
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_id]
  ring

private theorem jump_max (x y : I) (t : ℝ) :
    jump (max x y) t = jump x t*jump y t := by
  by_cases h : x.val < t <;> by_cases k : y.val < t <;>
    simp [jump,indicator,h,k]

private theorem jmul (x : I) (t : ℝ) :
    (Ioi x.val).indicator (fun z => z) t = jump x t*t := by
  by_cases h : x.val < t <;> simp [jump,indicator,h]

theorem point_inner (g : I → ℝ) (x y : I) :
    (∫ t, point g x t*point g y t ∂J) =
      G x y-average x*g y-average y*g x+g x*g y := by
  let f := fun x : I => (Ioi x.val).indicator (fun t => t)
  have ij (z : I) : Integrable (f z) J := int_t.indicator measurableSet_Ioi
  have ic : Integrable (fun t : ℝ => t^2) J := (continuous_id'.pow 2).integrableOn_Ioc
  have eq (t : ℝ) : point g x t*point g y t =
      jump (max x y) t-(f x t+f y t)-
      (jump x t*g y+jump y t*g x)+t^2+t*(g x+g y)+g x*g y := by
    unfold point f
    rw [jump_max,jmul,jmul]
    ring
  have a := (jump_int (max x y)).sub' ((ij x).add'' (ij y))
  have b := ((jump_int x).mul_const (g y)).add'' ((jump_int y).mul_const (g x))
  have k := int_t.mul_const (g x+g y)
  simp_rw [eq]
  rw [integral_add (((a.sub' b).add'' ic).add'' k) (integrable_const _),
    integral_add ((a.sub' b).add'' ic) k,integral_add (a.sub' b) ic,
    integral_sub a b,integral_sub (jump_int _) ((ij x).add'' (ij y)),
    integral_add (ij x) (ij y),integral_add ((jump_int x).mul_const _) ((jump_int y).mul_const _)]
  simp only [integral_mul_const,f,jump_first,jump_area]
  unfold J
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id,
    setIntegral_const,volume_real_Ioc,smul_eq_mul]
  norm_num [G,average]
  ring

variable (μ : Measure I) [IsProbabilityMeasure μ]

def cumulative (g : I → ℝ) (t : ℝ) := ∫ x, point g x t ∂μ

private theorem joint {g : I → ℝ} (hg : Continuous g) {f : ℝ → ℝ} (hi : Integrable f J) :
    Integrable (fun z : I × ℝ => point g z.1 z.2*f z.2) (μ.prod J) := by
  have i : Integrable (fun t => t*f t) J := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (h.continuousOn_mul (g := fun t => t) continuous_id'.continuousOn)
  have j : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : MeasurableSet {z : I × ℝ | z.1.val < z.2} :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_snd
  convert (((hi.comp_snd μ).indicator a).sub (i.comp_snd μ)).sub (j.mul_prod hi) using 1
  funext z
  by_cases h : z.1.val < z.2 <;> simp [point,jump,indicator,h] <;> ring

theorem average_pairing {g : I → ℝ} (hg : Continuous g) {f : ℝ → ℝ} (hi : Integrable f J) :
    (∫ t, cumulative μ g t*f t ∂J) = ∫ x, ∫ t, point g x t*f t ∂J ∂μ := by
  have a := integral_integral_swap (f := fun x t => point g x t*f t) (joint μ hg hi)
  rw [a]
  simp only [cumulative,integral_mul_const]

theorem primitive_square {g : I → ℝ} (hg : Continuous g) :
    (∫ t, (cumulative μ g t)^2 ∂J) =
      ∫ x, ∫ y, G x y-average x*g y-average y*g x+g x*g y ∂μ ∂μ := by
  have i : Integrable (cumulative μ g) J := by
    have h := (joint μ hg (integrable_const (1:ℝ))).integral_prod_right
    simpa [cumulative] using h
  have j (x : I) : Integrable (point g x) J :=
    ((jump_int x).sub int_t).sub (integrable_const _)
  simp_rw [sq]
  rw [average_pairing μ hg i]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [mul_comm (point g x _) (cumulative μ g _)]
  rw [average_pairing μ hg (j x)]
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [mul_comm (point g y _) (point g x _)]
  exact point_inner g x y

theorem interval_variance : (∫ t, (cumulative μ 0 t)^2 ∂J) =
    1/3-(∫ x, x.val*(1-x.val) ∂μ)-
      (∫ x, ∫ y, |x.val-y.val| ∂μ ∂μ)/2 := by
  have diag (x : I) : G x x = 1/3-x.val*(1-x.val) := by
    unfold G
    rw [max_self]
    ring
  have iv : Integrable (fun x : I => x.val*(1-x.val)) μ :=
    (show Continuous (fun x : I => x.val*(1-x.val)) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := green_variance μ
  simp_rw [diag] at h
  rw [integral_sub (integrable_const _) iv,integral_const] at h
  rw [primitive_square μ (g := 0) continuous_zero]
  simp only [Pi.zero_apply,mul_zero,sub_zero,add_zero]
  simp at h
  linarith only [h]

def cost (x y : I) := |x.val-y.val| * (1-|x.val-y.val|)

theorem circle_variance : (∫ t, (cumulative μ average t)^2 ∂J) =
    1/12-(∫ x, ∫ y, cost x y ∂μ ∂μ)/2 := by
  let K (x y : I) := G x y-average x*average y
  have kd (x : I) : K x x = 1/12 := by
    unfold K G average
    rw [max_self]
    ring
  have pair (x y : I) : K x x+K y y-2*K x y = cost x y := by
    have h := dipole x.val y.val
    unfold K cost average
    conv_rhs => rw [mul_sub,mul_one,← sq,sq_abs]
    linarith only [h]
  have h := Attractive.center μ K (by unfold K Function.uncurry G average; fun_prop)
  simp_rw [pair,kd] at h
  rw [primitive_square μ (g := average) (by unfold average; fun_prop)]
  have e (x y : I) :
      G x y-average x*average y-average y*average x+average x*average y = K x y := by
    unfold K
    ring
  simp_rw [e]
  simp at h
  linarith only [h]

theorem interval_select
    (h : 1/3 ≤ ∫ t, (cumulative μ 0 t)^2 ∂J) :
    ∃ x, μ = Measure.dirac x ∧ (x.val=0 ∨ x.val=1) := by
  rw [interval_variance] at h
  have hn : 0 ≤ ∫ x, x.val*(1-x.val) ∂μ := integral_nonneg
    (fun x => mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2))
  obtain ⟨x,e⟩ := distance_zero μ (by linarith only [hn,h])
  refine ⟨x,e,?_⟩
  rw [e,integral_dirac,integral_dirac,integral_dirac,sub_self,abs_zero] at h
  have hz : x.val*(1-x.val)=0 :=
    le_antisymm (by linarith) (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2))
  exact (mul_eq_zero.mp hz).imp_right fun hh => (sub_eq_zero.mp hh).symm

private theorem cost_nonneg (x y : I) : 0 ≤ cost x y := by
  have a : |x.val-y.val| ≤ 1 :=
    abs_le.mpr ⟨by linarith [x.property.1,y.property.2],by linarith [x.property.2,y.property.1]⟩
  exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr a)

/-- Equality means one site modulo identification of the endpoints. -/
theorem circle_select
    (h : 1/12 ≤ ∫ t, (cumulative μ average t)^2 ∂J) :
    ∃ x : I, ∀ᵐ y ∂μ, y=x ∨ |x.val-y.val|=1 := by
  rw [circle_variance] at h
  have hc : Continuous (fun x => ∫ y, cost x y ∂μ) := by
    simpa using continuous_parametric_integral_of_continuous
      (μ := μ) (f := cost) (by unfold Function.uncurry cost; fun_prop) isCompact_univ
  have nn : 0 ≤ fun x => ∫ y, cost x y ∂μ := fun x => integral_nonneg (cost_nonneg x)
  have iz := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg nn iz).mp
    (le_antisymm (by linarith only [h]) (integral_nonneg nn))).exists
  have each := (integral_eq_zero_iff_of_nonneg (cost_nonneg x)
    ((show Continuous (cost x) by unfold cost; fun_prop).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _))).mp hx
  refine ⟨x,?_⟩
  filter_upwards [each] with y hy
  have z : |x.val-y.val| * (1-|x.val-y.val|) = 0 := hy
  rcases mul_eq_zero.mp z with e|e
  · exact Or.inl (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp e)).symm)
  exact Or.inr (sub_eq_zero.mp e).symm

/-- On a neighborhood of a candidate site, the switching test is
strictly convex above its threshold and strictly concave below it.
Thus the active set is an interval, possibly empty. -/
theorem contact_interval {f g : ℝ → ℝ} {l r c : ℝ}
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (hl : f l ≤ c) (hr : f r ≤ c)
    (df : ∀ t ∈ Ioo l r, HasDerivAt f (g t) t)
    (up : ∀ t ∈ Ioo l r, c < f t → ∃ v, HasDerivAt g v t ∧ 0 < v)
    (down : ∀ t ∈ Ioo l r, f t < c → ∃ v, HasDerivAt g v t ∧ v < 0) :
    (∀ t ∈ Icc l r, f t ≤ c) ∧
      ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, f a = c → f b = c → ∀ t ∈ Icc a b, f t = c := by
  have h : ∀ t ∈ Icc l r, f t ≤ c := by
    apply Contrast.boundary_max cf cg hl hr
    intro t ht e
    obtain ⟨v,hv,p⟩ := up t ht e
    exact ⟨_,_,df t ht,hv,p,id,id⟩
  refine ⟨h,?_⟩
  intro a ha b hb ea eb t ht
  have sub := Icc_subset_Icc ha.1 hb.2
  have h' : ∀ s ∈ Icc a b, -f s ≤ -c := by
    apply Contrast.boundary_max (L := fun s => -f s) (D := fun s => -g s)
      (cf.mono sub).neg (cg.mono sub).neg (by simp [ea]) (by simp [eb])
    intro s hs e
    have h₁ : s ∈ Ioo l r := ⟨ha.1.trans_lt hs.1,hs.2.trans_le hb.2⟩
    obtain ⟨v,hv,p⟩ := down s h₁ (neg_lt_neg_iff.mp e)
    exact ⟨_,_,(df s h₁).neg,hv.neg,neg_pos.mpr p,id,id⟩
  exact le_antisymm (h t (sub ht)) (neg_le_neg_iff.mp (h' t ht))

/-- First integral for a contact. The four functions u,p,y,q are
the two modes and their spatial derivatives. The two identities on
the contact express the vanishing of the first two derivatives of
the switching profile. No derivative of V is needed. -/
theorem contact_formula {u p y q V : ℝ → ℝ} {z A B k c : ℝ}
    (cu : ContinuousOn u (Icc 0 c)) (cp : ContinuousOn p (Icc 0 c))
    (cy : ContinuousOn y (Icc 0 c)) (cq : ContinuousOn q (Icc 0 c))
    (p0 : p 0 = 0) (q0 : q 0 = 0)
    (du : ∀ t ∈ Ioo 0 c, HasDerivAt u (p t) t)
    (dp : ∀ t ∈ Ioo 0 c, HasDerivAt p ((z-A*V t)*u t) t)
    (dy : ∀ t ∈ Ioo 0 c, HasDerivAt y (q t) t)
    (dq : ∀ t ∈ Ioo 0 c, HasDerivAt q ((z-B*V t)*y t) t)
    (flat : ∀ t ∈ Ioo 0 c, y t*q t=k*u t*p t)
    (form : ∀ t ∈ Icc 0 c, q t^2-k*p t^2+z*(y t^2-k*u t^2) =
      V t*(B*y t^2-k*A*u t^2)) :
    ∀ x ∈ Icc 0 c, 0 < B*y x^2-k*A*u x^2 →
      V x = z*(y 0^2-k*u 0^2)*(B*y 0^2-k*A*u 0^2)/(B*y x^2-k*A*u x^2)^2 := by
  let U (t : ℝ) := q t^2-k*p t^2+z*(y t^2-k*u t^2)
  let D (t : ℝ) := B*y t^2-k*A*u t^2
  let d (t : ℝ) := 2*B*y t*q t-2*k*A*u t*p t
  have dd (t : ℝ) (ht : t ∈ Ioo 0 c) : HasDerivAt D (d t) t := by
    convert (((dy t ht).pow 2).const_mul B).sub
      (((du t ht).pow 2).const_mul (k*A)) using 1
    unfold d
    norm_num
    ring
  have dU (t : ℝ) (ht : t ∈ Ioo 0 c) : HasDerivAt U (-V t*d t) t := by
    convert (((dq t ht).pow 2).sub (((dp t ht).pow 2).const_mul k)).add
      ((((dy t ht).pow 2).sub (((du t ht).pow 2).const_mul k)).const_mul z) using 1
    unfold d
    norm_num
    linarith only [congrArg (z*·) (flat t ht)]
  have zero (t : ℝ) (ht : t ∈ Ioo 0 c) :
      HasDerivAt (fun s => U s*D s) 0 t := by
    convert (dU t ht).mul (dd t ht) using 1
    rw [show U t = V t*D t from form t (Ioo_subset_Icc_self ht)]
    ring
  intro x hx hy
  have e : U x*D x = U 0*D 0 := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h]
    have ct : ContinuousOn (fun s => U s*D s) (Icc 0 c) := by unfold U D; fun_prop
    obtain ⟨t,ht,v⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h
      (ct.mono (Icc_subset_Icc_right hx.2)) (fun s hs => zero s ⟨hs.1,hs.2.trans_le hx.2⟩)
    exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr h).ne').mp v).symm)
  rw [show U x = V x*D x from form x hx] at e
  rw [eq_div_iff (pow_ne_zero 2 hy.ne')]
  change V x*D x^2 = _
  rw [sq,← mul_assoc,e]
  simp [U,D,p0,q0]

/-- Leading excess for a constant interval with length b + ξ b³. -/
theorem flat_correction (H h ξ : ℝ) :
    (∫ t in (0:ℝ)..1, ((H/3-h*ξ)*t-H*t^3/3)^2) =
      (2*H/15-h*ξ)^2/3+4*H^2/1575 := by
  let a := H/3-h*ξ
  let F (t : ℝ) := a^2*t^3/3-2*a*H*t^5/15+H^2*t^7/63
  have df : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt F ((a*t-H*t^3/3)^2) t := by
    intro t _
    unfold F
    convert ((((hasDerivAt_pow 3 t).const_mul (a^2)).div_const 3).sub
      (((hasDerivAt_pow 5 t).const_mul (2*a*H)).div_const 15)).add
      (((hasDerivAt_pow 7 t).const_mul (H^2)).div_const 63) using 1
    norm_num
    ring
  have c : Continuous (fun t : ℝ => (a*t-H*t^3/3)^2) := by fun_prop
  change (∫ t in (0:ℝ)..1, (a*t-H*t^3/3)^2) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt df (c.intervalIntegrable _ _)]
  unfold F a
  ring

theorem best_length {H h ξ : ℝ} (hh : 0 < h) :
    (∫ t in (0:ℝ)..1, ((H/3-h*ξ)*t-H*t^3/3)^2) ≤ 4*H^2/1575 ↔
      ξ=2*H/(15*h) := by
  rw [flat_correction,eq_div_iff (by positivity)]
  constructor
  · intro a
    have e : 2*H/15-h*ξ=0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [a]) (sq_nonneg _))
    linarith only [e]
  intro a
  rw [show 2*H/15-h*ξ = 0 by linarith only [a]]
  simp

end Spectral.HighMean
