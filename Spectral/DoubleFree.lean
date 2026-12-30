import Spectral.DoubleCost

/-! Free-interval estimates for the lower periodic member.
The variables F and e are normalized energy derivatives, R is
the terminal ground slope times length, and L and U are the two
scaled second derivatives. The input identities are stated below. -/
noncomputable section
open Real Spectral.DoubleCost
namespace Spectral.DoubleFree

theorem ground {x R F U : ℝ} (hx : 0 < x) (hx' : x < π/2)
    (hr : 0 < R) (slope : R*cos x = x*sin x)
    (diff : (1+2*F)*x^2 = R*(1+R))
    (dd : U*(1+R) = (1+2*F)*(R*(1+F)-F/2)) :
    R*(4+R)/6 ≤ F ∧ U < F*(1+2*F) := by
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith only [hx,hx'])
  have h := (div_le_iff₀ hs).mp (Attractive.trig_domain hx hx').2
  have a : (1+R/3)*x^2 ≤ R := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [congrArg (· * x) slope, mul_le_mul_of_nonneg_left h hr.le]
  have f : R*(4+R)/6 ≤ F := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    linarith only [diff,mul_le_mul_of_nonneg_left a
      (show 0 ≤ 1+R by positivity)]
  have r : 2*R < 3*F := by linarith only [f,sq_pos_of_pos hr]
  refine ⟨f,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+R by positivity)
  linarith only [dd,mul_lt_mul_of_pos_left r
    (show 0 < 1+2*F by linarith only [r,hr])]

/-- The three strict estimates used when F exceeds one half. -/
theorem quadratics {θ : ℝ} (h : 0 < θ) (u : θ < 1) :
    4 < W θ*(1-13/50*θ)^2 ∧ 3 < W θ*(1-3/10*θ)^2 ∧
    5/2 < W θ*(1-1/2*θ)^2 := by
  have hn := sub_pos.mpr u
  have a := mul_nonneg hn.le (sq_nonneg (θ-3/4))
  unfold W
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [a,sq_nonneg (θ-236023/358896)]
  · field_simp
    linarith only [a,sq_nonneg (θ-8023/11376)]
  · field_simp
    linarith only [a,sq_nonneg (θ-319/432)]

theorem large {θ F R u C : ℝ} (h : 0 < θ) (h' : θ < 1)
    (hr : 0 < R) (hf : R*(4+R)/6 ≤ F) (hf' : 1/2 < F)
    (hu : u ≤ C*θ*F) (hc : 5*(4+R)*C ≤ 3*(1+R)) (hc' : C ≤ 1/2) :
    F*(1+2*F) < W θ*(F-u)^2 := by
  have hp := sub_pos.mpr h'
  have wp : 0 < W θ := by unfold W; positivity
  have fp : 0 < F := by linarith only [hf']
  obtain ⟨h₁,h₂,h₃⟩ := quadratics h h'
  have compare (c k : ℝ) (bc : C ≤ c) (pc : c ≤ 1/2)
      (est : k < W θ*(1-c*θ)^2) (size : 1+2*F ≤ k*F) :
      F*(1+2*F) < W θ*(F-u)^2 := by
    have pos : 0 < 1-c*θ := by linarith only [h',mul_le_mul_of_nonneg_right bc h.le,
      mul_le_mul_of_nonneg_right pc h.le]
    have cmp : (1-c*θ)*F ≤ F-u := by
      linarith only [hu,mul_le_mul_of_nonneg_right bc (mul_pos h fp).le]
    have lt : F*(1+2*F) < W θ*((1-c*θ)*F)^2 := by
      linarith only [mul_lt_mul_of_pos_right est (sq_pos_of_pos fp),
        mul_le_mul_of_nonneg_left size fp.le]
    refine lt.trans_le (mul_le_mul_of_nonneg_left ?_ wp.le)
    exact pow_le_pow_left₀ (mul_pos pos fp).le cmp _
  have cv (c : ℝ) (bound : 3*(1+R) ≤ 5*(4+R)*c) : C ≤ c :=
    le_of_mul_le_mul_left (hc.trans bound) (by positivity)
  rcases le_or_gt F 1 with a|a
  · have r : R ≤ 6/5 := by
      by_contra! b
      nlinarith only [hf,a,b]
    exact compare _ _ (cv _ (by linarith only [r])) (by norm_num) h₁
      (by linarith only [hf'])
  rcases le_or_gt F 2 with b|b
  · have r : R ≤ 2 := by
      by_contra! q
      nlinarith only [hf,b,q]
    exact compare _ _ (cv _ (by linarith only [r])) (by norm_num) h₂
      (by linarith only [a])
  exact compare _ _ hc' le_rfl h₃ (by linarith only [b])

def reserve (θ R κ e : ℝ) := (1-κ)*((1-κ)*e^2*W θ+17/30*R*W₂ θ)

/-- Keep enough of the mixed term to absorb the contact integral. -/
theorem keep {θ R κ f e : ℝ} (h : 0 < θ) (h' : θ < 1)
    (hk : κ ≤ 1) (he : 0 < e) (hz : 0 ≤ f-e)
    (hn : κ*e ≤ θ*f) (hs : 17/30*R ≤ e*(f-e)) :
    (f-e)*f+2*(f-e)^2+reserve θ R κ e ≤ W θ*(f-κ*e)^2 ∧
    W θ*(f-e)^2+reserve θ R κ e ≤ W θ*(f-κ*e)^2 := by
  have hn' := sub_pos.mpr h'
  have wp : 0 < W₂ θ := by unfold W₂; positivity
  have k := sub_nonneg.mpr hk
  have a : reserve θ R κ e ≤
      (1-κ)*((1-κ)*e^2*W θ+e*(f-e)*W₂ θ) := by
    unfold reserve
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right hs wp.le) _) k
  have b : f ≤ (f-κ*e)/(1-θ) := by
    rw [le_div_iff₀ hn']
    linarith only [hn]
  have d : 2 ≤ 2/θ := by
    rw [le_div_iff₀ h]
    linarith only [h']
  constructor
  · apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b hz)
      (mul_le_mul_of_nonneg_right d (sq_nonneg (f-e)))) a).trans
    unfold W W₂
    exact le_of_eq (by ring)
  · have pos : 0 ≤ (1-κ)*e*(f-e)/(1-θ) := by positivity
    apply (add_le_add le_rfl a).trans
    unfold W W₂
    apply le_of_sub_nonneg
    convert pos using 1
    ring

theorem small {F R u C v κ t U : ℝ} (hr : 0 < R)
    (hf : R*(4+R)/6 ≤ F) (hf' : F ≤ 1/2)
    (hc : 5*(4+R)*C ≤ 3*(1+R))
    (hu : 0 < u) (hu' : u ≤ C*F)
    (hv : 1+2*u-2*C*F ≤ v^2) (hv' : v^2 ≤ 1)
    (ht : 0 < t) (ht' : t ≤ κ) (hk : κ ≤ 1)
    (hU : U ≤ F*(1+2*F)) :
    t*U < (F-u)*(1+F)+2*(F-u)^2+κ^2*u*v^2 := by
  have b : R ≤ 2/3 := by
    by_contra! q
    nlinarith only [hf,hf',q]
  have fp : 0 < F := lt_of_lt_of_le (by positivity) hf
  have c : C ≤ 3/14 := by
    apply le_of_mul_le_mul_left _ (show 0 < 5*(4+R) by positivity)
    linarith only [hc,b]
  have d : u ≤ 3/14*F := hu'.trans (mul_le_mul_of_nonneg_right c fp.le)
  have l : 0 < F^2-(5+2*C)*F*u+4*u^2 := by
    linarith only [mul_le_mul_of_nonneg_right c (mul_pos fp hu).le,
      mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ 32/7*F-4*u by linarith only [d,fp]),
      sq_pos_of_pos fp]
  have v₁ : 0 < F*(1+2*F) := by positivity
  have t₁ := mul_le_mul_of_nonneg_left hU ht.le
  have t₂ := mul_le_mul_of_nonneg_right ht' v₁.le
  have t₃ : (1+κ)*(u*v^2) ≤ F*(1+2*F) := by
    have a : u*v^2 ≤ u := by nlinarith only [hu,hv']
    linarith only [a,d,fp,mul_le_mul_of_nonneg_right hk
      (show 0 ≤ u*v^2 by positivity),sq_nonneg F]
  linarith only [l,mul_le_mul_of_nonneg_right hv hu.le,t₁,t₂,
    mul_le_mul_of_nonneg_left t₃ (sub_nonneg.mpr hk)]

/-- The case S'(B)/ℓ ≤ 1. The hypothesis on L discards only
the nonnegative first term of the second derivative identity. -/
theorem below {θ R F D v t κ U L : ℝ} (h : 0 < θ) (h' : θ < 1)
    (hr : 0 < R) (hf : R*(4+R)/6 ≤ F)
    (hd : 0 ≤ D) (hd' : D ≤ 1/2)
    (hv : v^2 ≤ 1-2*D) (ht : 0 < t) (ht' : t ≤ κ) (hk : κ ≤ 1)
    (hn : κ*(1-D) ≤ θ*(1+F))
    (hu : U ≤ F*(1+2*F)) (hl : -v^2*D/θ ≤ L) :
    1-D < 1+F ∧
    reserve θ R κ (1-D) < W θ*(1+F-κ*(1-D))^2+κ^2/θ*L-t*U := by
  have fp : 0 < F := lt_of_lt_of_le (by positivity) hf
  have ep : 0 < 1-D := by linarith only [hd']
  have ze : 0 < 1+F-(1-D) := by linarith only [fp,hd]
  have kk := ht.trans_le ht'
  have sz : 17/30*R ≤ (1-D)*(1+F-(1-D)) := by
    have a : 17/30*R ≤ F := by linarith only [hf,sq_nonneg R,hr]
    have b : 17/30*R ≤ F/2+1/4 := by
      linarith only [hf,sq_nonneg (R-7/5)]
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1-2*D by linarith only [hd']),
      mul_le_mul_of_nonneg_left b hd,mul_nonneg hd (show 0 ≤ 1/2-D by linarith only [hd'])]
  have keep₁ := (keep h h' hk ep ze.le hn sz).1
  have a : -D*(1+F)^2 ≤ κ^2/θ*L := by
    have y : κ^2*v^2 ≤ (θ*(1+F))^2 := by
      have l := mul_le_mul_of_nonneg_left (show v^2 ≤ (1-D)^2 by
        nlinarith only [hv,sq_nonneg D]) (sq_nonneg κ)
      have r := pow_le_pow_left₀ (mul_pos kk ep).le hn 2
      rw [mul_pow] at r
      exact l.trans r
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ κ^2/θ by positivity))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left y hd]
  have b : t*U ≤ F*(1+2*F) := by
    apply (mul_le_mul_of_nonneg_left hu ht.le).trans
    exact mul_le_of_le_one_left (by positivity) (ht'.trans hk)
  refine ⟨by linarith only [ze],?_⟩
  linarith only [a,b,keep₁,mul_pos ep (sq_pos_of_pos fp),mul_nonneg fp.le hd,sq_nonneg D]

/-- For S'(B)/ℓ > 1 write u=e-1. The small range uses the
variance term, while for larger F the terminal term alone suffices. -/
theorem above {θ R F u C v t κ U L : ℝ} (h : 0 < θ) (h' : θ < 1)
    (hr : 0 < R) (hf : R*(4+R)/6 ≤ F)
    (hc : 5*(4+R)*C ≤ 3*(1+R)) (hc' : C ≤ 1/2)
    (hu : 0 < u) (hu' : u ≤ C*θ*F) (hr' : u ≤ R*(1+R)/10)
    (hv : 1+2*u-2*C*F ≤ v^2) (hv' : v^2 ≤ 1)
    (ht : 0 < t) (ht' : t ≤ κ) (hk : κ ≤ 1)
    (hn : κ*(1+u) ≤ θ*(1+F))
    (hU : U ≤ F*(1+2*F)) (hl : u*v^2/θ ≤ L) :
    1+u < 1+F ∧
    reserve θ R κ (1+u) < W θ*(1+F-κ*(1+u))^2+κ^2/θ*L-t*U := by
  have fp : 0 < F := lt_of_lt_of_le (by positivity) hf
  have cp : 0 < C := pos_of_mul_pos_left
    (pos_of_mul_pos_left (hu.trans_le hu') fp.le) h.le
  have uf : u ≤ C*F := hu'.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right cp.le h'.le) fp.le)
  have z : 17/30*R ≤ F-u := by
    linarith only [hf,hr',sq_nonneg R]
  have z' : 0 < F-u := lt_of_lt_of_le (by positivity) z
  have ep : 0 < 1+u := by positivity
  have sz : 17/30*R ≤ (1+u)*(1+F-(1+u)) := by
    linarith only [z,mul_pos hu z']
  have ⟨a,b⟩ := keep h h' hk ep (by linarith only [z']) hn sz
  have l : κ^2*u*v^2 ≤ κ^2/θ*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show 0 ≤ κ^2/θ by positivity))
    have m := mul_le_mul_of_nonneg_left (show θ^2 ≤ 1 by nlinarith only [h,h'])
      (show 0 ≤ κ^2*v^2 by positivity)
    field_simp
    linarith only [m]
  refine ⟨by linarith only [z'],?_⟩
  rcases le_or_gt F (1/2) with hi|hi
  · have lo := small hr hf hi hc hu uf hv hv' ht ht' hk hU
    linarith only [lo,a,l]
  have lo := large h h' hr hf hi hu' hc hc'
  have q : t*U ≤ F*(1+2*F) := (mul_le_mul_of_nonneg_left hU ht.le).trans
    (mul_le_of_le_one_left (by positivity) (ht'.trans hk))
  linarith only [lo,b,l,q,show 0 ≤ κ^2*u*v^2 by positivity]

end Spectral.DoubleFree
