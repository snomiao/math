import Spectral.DoubleFree

/-! Reduction of the free matching equations at a double level
to the two cases in DoubleFree. The normalization inequality
and the two slope derivative identities are inputs. -/
noncomputable section
open Real Spectral.DoubleCost Spectral.DoubleFree
namespace Spectral.DoublePhase

theorem large_phase {y : ℝ} (hy : π/2 < y)
    (negative : 2*y*(cos (2*y)/sin (2*y)) < 1) : 5 < y^2 := by
  by_contra! h
  have u : y ≤ 2237/1000 := by
    by_contra! bad
    nlinarith only [h,bad]
  have yp := pi_div_two_pos.trans hy
  have v : 0 < π/2-(2*y-π) := by linarith only [pi_gt_d2,u]
  have w : π/2-(2*y-π) < π/2 := by linarith only [hy]
  have a := lt_tan v w
  rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,cos_sub_pi,
    sin_sub_pi,neg_div_neg_eq] at a
  have b : 1 < 2*y*(π/2-(2*y-π)) := by
    have p := mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ 4*y+4*(2237/1000)-3*π by linarith only [hy,pi_lt_d2])
    linarith only [p,pi_gt_d2]
  linarith only [negative,b,mul_lt_mul_of_pos_left a (show 0 < 2*y by positivity)]

theorem frequency {x y R F C : ℝ} (hx : 0 < x) (hx' : x < π/2)
    (hr : 0 < R) (hf : R*(4+R)/6 ≤ F) (hy : 5 < y^2)
    (slope : R*cos x = x*sin x) (diff : (1+2*F)*x^2 = R*(1+R))
    (hc : 2*y^2*F*C = R*(1+R)) :
    5*(4+R)*C ≤ 3*(1+R) ∧ C ≤ 1/2 := by
  have fp : 0 < F := lt_of_lt_of_le (by positivity) hf
  have cp : 0 < C := pos_of_mul_pos_right
    (show 0 < 2*y^2*F*C by rw [hc]; positivity) (by positivity)
  have hπ := pi_pos
  constructor
  · apply le_of_mul_le_mul_left _ hr
    linarith only [hc,mul_le_mul_of_nonneg_right hf cp.le,
      mul_lt_mul_of_pos_right hy (mul_pos fp cp)]
  have hs := mul_lt_sin hx hx'
  have p : 2*x < π*sin x := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hπ] at hs
    linarith only [hs]
  have b : cos x ≤ π/2-x := by
    simpa only [sin_pi_div_two_sub] using sin_le (sub_nonneg.mpr hx'.le)
  have d : x^2 ≤ R*(π/2)*(π/2-x) := by
    linarith only [mul_lt_mul_of_pos_right p hx,congrArg (π * ·) slope,
      mul_le_mul_of_nonneg_left b (mul_pos hr hπ).le]
  have upper : y^2*C ≤ π^2/4 := by
    apply le_of_mul_le_mul_left _ fp
    have r : 2*R ≤ 3*F := by linarith only [hf,sq_nonneg R]
    have m := mul_le_mul_of_nonneg_right r
      (mul_pos pi_div_two_pos (sub_pos.mpr hx')).le
    have l := mul_pos (mul_pos (sub_pos.mpr hx')
      (show 0 < π/8+x by positivity)) fp
    linarith only [diff,hc,d,m,l]
  apply le_of_mul_le_mul_left _ (show 0 < y^2 by linarith only [hy])
  nlinarith only [upper,hy,pi_lt_d2,hπ]

theorem normalize {F e f κ θ m n : ℝ}
    (hf : 0 < f) (lt : e < f)
    (hk : 0 < κ) (hm : 0 ≤ m) (hn : m ≤ n)
    (id : θ*(f+m) = κ*(e+n)) (scale : f = 1+F) :
    κ*e ≤ θ*(1+F) := by
  rw [← scale]
  apply le_of_mul_le_mul_right _ (show 0 < f+m by positivity)
  linarith only [congrArg (· * f) id,
    mul_le_mul_of_nonneg_left (mul_le_mul lt.le hn hm hf.le) hk.le]

/-- The normalized identities for S' and S'' in the free interval. -/
def First (e y R θ v : ℝ) :=
  2*(1-e)*y^2 = (1-v^2)*y^2-θ*R*(1+θ*R)

def Second (L e y R θ v : ℝ) :=
  L = R*(1-e+2*θ*R*e)/(2*y^2)-v^2*(1-e)/θ

theorem negative_case {y θ u v R F C L : ℝ}
    (hy : 5 < y^2) (h : 0 < θ) (h' : θ < 1) (hu : 0 < u)
    (hr : 0 < R) (hv : v^2 ≤ 1) (hc : 2*y^2*F*C = R*(1+R))
    (hd : First (1+u) y R θ v) (hl : Second L (1+u) y R θ v) :
    u ≤ C*θ*F ∧ u ≤ R*(1+R)/10 ∧ 1+2*u-2*C*F ≤ v^2 ∧ u*v^2/θ ≤ L := by
  unfold First at hd
  unfold Second at hl
  have yp : 0 < y^2 := by linarith only [hy]
  have r := mul_pos h hr
  have x : θ*R ≤ R := mul_le_of_le_one_left hr.le h'.le
  have a : 2*u*y^2 ≤ θ*R*(1+θ*R) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hv yp.le]
  have b := mul_le_mul_of_nonneg_left (add_le_add_right x 1) r.le
  have c : θ*R*(1+θ*R) ≤ R*(1+R) := by
    linarith only [b,mul_le_mul_of_nonneg_right x (show 0 ≤ 1+R by positivity)]
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ yp
    linarith only [a,congrArg (θ * ·) hc,b]
  · linarith only [a,c,mul_lt_mul_of_pos_left hy hu]
  · apply le_of_mul_le_mul_right _ yp
    linarith only [hd,hc,c]
  · have p : 0 ≤ 1-(1+u)+2*θ*R*(1+u) := by
      rcases le_total (1/2) (θ*R) with l|l
      · linarith only [l,mul_le_mul_of_nonneg_right l hu.le]
      · linarith only [a,mul_lt_mul_of_pos_left hy hu,r,
          mul_le_mul_of_nonneg_left l r.le,mul_pos r hu]
    rw [hl]
    have d : 0 ≤ R*(1-(1+u)+2*θ*R*(1+u))/(2*y^2) := by positivity
    apply le_of_sub_nonneg
    convert d using 1
    ring

/-- Free comparison in either objective. The normalization is
written after division by each squared terminal amplitude. -/
theorem estimate {x y θ R F U e v L t κ m n : ℝ}
    (hx : 0 < x) (hx' : x < π/2) (hy : π/2 < y)
    (hr : 0 < R) (h : 0 < θ) (h' : θ < 1)
    (slope : R*cos x = x*sin x) (diff : (1+2*F)*x^2 = R*(1+R))
    (dd : U*(1+R) = (1+2*F)*(R*(1+F)-F/2))
    (angle : 2*(1-e)*y^2 = θ*R*(2*y*(cos (2*y)/sin (2*y))-1))
    (hv : v^2 ≤ 1) (hd : First e y R θ v) (hl : Second L e y R θ v)
    (ht : 0 < t) (ht' : t ≤ κ) (hk : κ ≤ 1)
    (hm : 0 ≤ m) (hn : m ≤ n) (id : θ*(1+F+m) = κ*(e+n)) :
    0 < 1+F-κ*e ∧
    reserve θ R κ e < W θ*(1+F-κ*e)^2+κ^2/θ*L-t*U := by
  have ⟨hf,hU⟩ := ground hx hx' hr slope diff dd
  have fp : 0 < F := lt_of_lt_of_le (by positivity) hf
  have yp := pi_div_two_pos.trans hy
  have y₂ := sq_pos_of_pos yp
  have kk := ht.trans_le ht'
  have htR := mul_pos h hr
  have init : 1/2 ≤ e := by
    unfold First at hd
    apply le_of_mul_le_mul_right _ y₂
    linarith only [hd,mul_nonneg (sq_nonneg v) y₂.le,
      mul_pos htR (show 0 < 1+θ*R by positivity)]
  have ep : 0 < e := by linarith only [init]
  have aux : e < 1+F ∧
      reserve θ R κ e < W θ*(1+F-κ*e)^2+κ^2/θ*L-t*U := by
    rcases le_or_gt e 1 with eu|eu
    · have lt : e < 1+F := by linarith only [eu,fp]
      have nor := normalize (by positivity) lt kk hm hn id rfl
      have a : v^2 ≤ 1-2*(1-e) := by
        unfold First at hd
        apply le_of_mul_le_mul_right _ y₂
        linarith only [hd,mul_pos htR (show 0 < 1+θ*R by positivity)]
      have l : -v^2*(1-e)/θ ≤ L := by
        unfold Second at hl
        have d : 0 ≤ 1-e+2*θ*R*e := add_nonneg (sub_nonneg.mpr eu) (by positivity)
        rw [hl,neg_mul,neg_div]
        rw [sub_eq_add_neg _ (v^2*(1-e)/θ)]
        exact le_add_of_nonneg_left (by positivity)
      have res := below h h' hr hf (sub_nonneg.mpr eu)
        (by linarith only [init]) a ht ht' hk
        (by simpa only [sub_sub_cancel] using nor) hU.le l
      simpa only [sub_sub_cancel] using res
    · have a : 5 < y^2 := by
        apply large_phase hy
        apply lt_of_mul_lt_mul_left _ htR.le
        linarith only [angle,mul_neg_of_neg_of_pos (sub_neg.mpr eu) y₂]
      let C := R*(1+R)/(2*y^2*F)
      have c : 2*y^2*F*C = R*(1+R) := by
        unfold C
        field_simp
      have ⟨hc,hc'⟩ := frequency hx hx' hr hf a slope diff c
      have b : 1+(e-1) = e := by ring
      have ⟨u₁,u₂,u₃,u₄⟩ := negative_case a h h' (sub_pos.mpr eu)
        hr hv c (by rwa [b]) (L := L) (by rwa [b])
      have d : e < 1+F := by linarith only [hf,u₂,sq_nonneg R,hr]
      have nor := normalize (by positivity) d kk hm hn id rfl
      have res := above h h' hr hf hc hc' (sub_pos.mpr eu)
        u₁ u₂ u₃ hv ht ht' hk (by rwa [b]) hU.le u₄
      rwa [b] at res
  exact ⟨sub_pos.mpr ((mul_le_of_le_one_left ep.le hk).trans_lt aux.1),aux.2⟩

end Spectral.DoublePhase
