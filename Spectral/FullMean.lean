import Spectral.CapRatio

/-! Sup norm at high prescribed mean. The switch test, stability
inequality and shape minimization are stated independently of the
analytic construction of the eigenfunctions and its remainder bounds. -/

noncomputable section
open Set Real MeasureTheory Filter
namespace Spectral.FullMean

/-- Necessary switch tests, written as a single variational inequality.
C is the direct join, zero is the step. -/
def Switch (P : ℝ → ℝ) (C x : ℝ) : Prop :=
  x ∈ Icc 0 C ∧ ∀ y ∈ Icc 0 C, 0 ≤ P x * (y-x)

theorem ends {P : ℝ → ℝ} {C : ℝ} (hc : 0 < C) :
    (Switch P C 0 ↔ 0 ≤ P 0) ∧ (Switch P C C ↔ P C ≤ 0) := by
  constructor
  · constructor
    · intro h
      exact nonneg_of_mul_nonneg_left (h.2 C (right_mem_Icc.mpr hc.le)) (by linarith)
    intro h
    exact ⟨left_mem_Icc.mpr hc.le, fun y hy =>
      mul_nonneg h (sub_nonneg.mpr hy.1)⟩
  constructor
  · intro h
    have a := h.2 0 (left_mem_Icc.mpr hc.le)
    exact nonpos_of_mul_nonneg_left a (by linarith)
  intro h
  exact ⟨right_mem_Icc.mpr hc.le, fun y hy =>
    mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hy.2)⟩

theorem interior_switch {P : ℝ → ℝ} {C x : ℝ} (hx : x ∈ Ioo 0 C) :
    Switch P C x ↔ P x = 0 := by
  constructor
  · intro h
    have hc := hx.1.le.trans hx.2.le
    exact le_antisymm
      (nonpos_of_mul_nonneg_left (h.2 0 (left_mem_Icc.mpr hc)) (sub_neg.mpr hx.1))
      (nonneg_of_mul_nonneg_left (h.2 C (right_mem_Icc.mpr hc)) (sub_pos.mpr hx.2))
  intro h
  exact ⟨Ioo_subset_Icc_self hx, by simp [h]⟩

theorem unique_switch {P : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (cont : ContinuousOn P (Icc 0 C)) (inc : StrictMonoOn P (Icc 0 C)) :
    ∃! x, Switch P C x := by
  have exists_switch : ∃ x, Switch P C x := by
    by_cases h : 0 ≤ P 0
    · exact ⟨0, (ends hc).1.mpr h⟩
    by_cases k : P C ≤ 0
    · exact ⟨C, (ends hc).2.mpr k⟩
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc hc.le cont
      (show (0:ℝ) ∈ Icc (P 0) (P C) from ⟨(not_le.mp h).le,(not_le.mp k).le⟩)
    exact ⟨x,hx,by simp [e]⟩
  have le {x y : ℝ} (sx : Switch P C x) (sy : Switch P C y) : y ≤ x := by
    by_contra! h
    have a := mul_pos (sub_pos.mpr (inc sx.1 sy.1 h)) (sub_pos.mpr h)
    linarith only [a,sx.2 y sy.1,sy.2 x sx.1]
  obtain ⟨x,hx⟩ := exists_switch
  exact ⟨x,hx,fun _ hy => le_antisymm (le hx hy) (le hy hx)⟩

/-- Weighted second Taylor coefficient on a negative arc. -/
def arc (b c : ℝ) : ℝ := c^2/2+b*c/3+b^2/6

theorem arc_integral (b c : ℝ) :
    2*(∫ t in (0:ℝ)..1, (1-t)*(c+(b-c)*t)^2) = arc b c := by
  let F (t : ℝ) := c^2*t+(2*c*(b-c)-c^2)*t^2/2+
    ((b-c)^2-2*c*(b-c))*t^3/3-(b-c)^2*t^4/4
  have d : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt F ((1-t)*(c+(b-c)*t)^2) t := by
    intro t _
    unfold F
    convert (((((hasDerivAt_id' t).const_mul (c^2)).add
      (((hasDerivAt_pow 2 t).const_mul (2*c*(b-c)-c^2)).div_const 2)).add
      (((hasDerivAt_pow 3 t).const_mul ((b-c)^2-2*c*(b-c))).div_const 3)).sub
      (((hasDerivAt_pow 4 t).const_mul ((b-c)^2)).div_const 4)) using 1
    norm_num
    ring
  have ct : Continuous (fun t : ℝ => (1-t)*(c+(b-c)*t)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (ct.intervalIntegrable _ _)]
  unfold F arc
  ring

theorem arc_growth {b : ℝ} (hb : 0 < b) : StrictMonoOn (arc b) (Ici 0) := by
  intro x hx y _ h
  have p : 0 ≤ x := hx
  have sq : x^2 ≤ y^2 := by gcongr
  unfold arc
  linarith only [sq,mul_lt_mul_of_pos_left h hb]

theorem width (K δ : ℝ) :
    4*K*(arc (δ/2) (δ/2)-arc (δ/2) 0) = 5*K*δ^2/6 := by
  unfold arc
  ring

theorem cubic_gain {d : ℝ} (hd : 0 < d) :
    ((d/4-1)-(-1/d))/3 = (2-d)^2/(12*d) := by field_simp; ring

/-- Limiting contact length at a fixed fraction of the transition. -/
def fraction (θ : ℝ) := (√(1+15*θ)-1)/3

theorem fraction_equation {θ : ℝ} (h : θ ∈ Icc (0:ℝ) 1) :
    fraction θ ∈ Icc (0:ℝ) 1 ∧ 3*(fraction θ)^2+2*fraction θ=5*θ := by
  have u : 0 ≤ 1+15*θ := by linarith only [h.1]
  have lo : 1 ≤ √(1+15*θ) := (le_sqrt zero_le_one u).mpr (by linarith only [h.1])
  have hi : √(1+15*θ) ≤ 4 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h.2]⟩
  unfold fraction
  exact ⟨⟨by linarith,by linarith⟩,by linarith only [Real.sq_sqrt u]⟩

theorem fraction_error {θ p ε : ℝ} (h : θ ∈ Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (he : |3*p^2+2*p-5*θ| ≤ ε) :
    |p-fraction θ| ≤ ε/2 := by
  obtain ⟨hf,eq⟩ := fraction_equation h
  have id : 3*p^2+2*p-5*θ = (p-fraction θ)*(2+3*(p+fraction θ)) := by
    linarith only [eq]
  have h2 : 2 ≤ 2+3*(p+fraction θ) := by linarith only [hp,hf.1]
  rw [id,abs_mul,abs_of_pos (show 0 < 2+3*(p+fraction θ) by linarith)] at he
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans he)

theorem layer_coefficient_pos {θ : ℝ} (ht : 0 < θ) (h : θ ≤ 1) :
    0 < ∫ t in (0:ℝ)..1,
      ((1+5*θ)/6*min t (fraction θ)-(min t (fraction θ))^3/3)^2 := by
  obtain ⟨hf,eq⟩ := fraction_equation ⟨ht.le,h⟩
  have hp : 0 < fraction θ := by
    rcases hf.1.eq_or_lt with e|e
    · rw [← e] at eq
      linarith
    exact e
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    (fun _ _ => sq_nonneg _) ⟨fraction θ,hf,?_⟩
  rw [min_self]
  have p : 0 < (1+5*θ)/6-(fraction θ)^2/3 := by
    linarith only [eq, hp, sq_nonneg (fraction θ)]
  exact pow_pos (by linarith only [mul_pos p hp]) 2

/-- The derivatives of the two level functions and of their moments
imply the ratio Hessian on a segment of weights. -/
theorem ratio_hessian {A B m n : ℝ → ℝ} {t U Y : ℝ} (ha : 0 < A t) (hb : 0 < B t)
    (ga : HasDerivAt A (A t*m t) t) (gb : HasDerivAt B (B t*n t) t)
    (gm : HasDerivAt m (m t^2-2*U/A t) t)
    (gn : HasDerivAt n (n t^2-2*Y/B t) t) :
    HasDerivAt (fun s => B s / A s) (B t/A t*(n t-m t)) t ∧
    HasDerivAt (fun s => B s / A s * (n s-m s))
      (2*(B t/A t)*(n t^2-m t*n t+U/A t-Y/B t)) t := by
  have dr : HasDerivAt (fun s => B s / A s) (B t/A t*(n t-m t)) t := by
    convert gb.fun_div ga ha.ne' using 1
    field_simp
  refine ⟨dr,?_⟩
  convert dr.mul (gn.sub gm) using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem level_hessian {A m : ℝ → ℝ} {t U : ℝ} (ha : 0 < A t)
    (ga : HasDerivAt A (A t*m t) t) (gm : HasDerivAt m (m t^2-2*U/A t) t) :
    HasDerivAt (fun s => A s*m s) (2*A t*m t^2-2*U) t := by
  convert ga.mul gm using 1
  field_simp
  ring

private theorem taylor_lower {F g : ℝ → ℝ} {k : ℝ}
    (dF : ∀ t ∈ Icc 0 1, HasDerivAt F (g t) t)
    (dg : ∀ t ∈ Icc 0 1, ∃ y, 2*k ≤ y ∧ HasDerivAt g y t) :
    g 0+k ≤ F 1-F 0 := by
  have cf : ContinuousOn F (Icc 0 1) :=
    fun t ht => (dF t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    obtain ⟨y,_,h⟩ := dg t ht
    exact h.continuousAt.continuousWithinAt
  have d : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x => F x-k*x^2) (g t-2*k*t) t := by
    intro t ht
    convert (dF t (Ioo_subset_Icc_self ht)).sub
      ((hasDerivAt_pow 2 t).const_mul k) using 1
    norm_num
    ring
  obtain ⟨t,ht,mv⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one (by fun_prop) d
  have bound (s : ℝ) (hs : s ∈ Ioo 0 t) : 2*k ≤ deriv g s := by
    obtain ⟨y,hy,h⟩ := dg s ⟨hs.1.le,(hs.2.trans ht.2).le⟩
    rwa [h.deriv]
  have df : DifferentiableOn ℝ g (Ioo 0 t) := by
    intro s hs
    obtain ⟨y,_,h⟩ := dg s ⟨hs.1.le,(hs.2.trans ht.2).le⟩
    exact h.differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,h⟩ := exists_deriv_eq_slope g ht.1 (cg.mono (Icc_subset_Icc_right ht.2.le)) df
  have aux := bound s hs
  rw [h,le_div_iff₀ (sub_pos.mpr ht.1)] at aux
  norm_num at mv
  linarith only [aux,mv]

/-- Integrating an error bound on the Hessian on the unit segment. -/
theorem stability_error {F g : ℝ → ℝ} {C N E : ℝ}
    (dF : ∀ t ∈ Icc 0 1, HasDerivAt F (g t) t)
    (dg : ∀ t ∈ Icc 0 1, ∃ y, |y-2*C*N^2| ≤ 2*E ∧ HasDerivAt g y t) :
    |F 1-F 0-g 0-C*N^2| ≤ E := by
  have lower : g 0+(C*N^2-E) ≤ F 1-F 0 := by
    apply taylor_lower dF
    intro t ht
    obtain ⟨y,hy,h⟩ := dg t ht
    exact ⟨y,by linarith only [(abs_le.mp hy).1],h⟩
  have upper : -g 0+(-C*N^2-E) ≤ -F 1- -F 0 := by
    apply taylor_lower (F := fun s => -F s) (g := fun s => -g s)
      (fun t ht => (dF t ht).neg)
    intro t ht
    obtain ⟨y,hy,h⟩ := dg t ht
    exact ⟨-y,by linarith only [(abs_le.mp hy).2],h.neg⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem stability_bounds {D L C N M K δ : ℝ} (hk : 0 ≤ K)
    (hm : M ≤ δ) (hm' : 0 ≤ M) (absorb : 2*K*δ*M ≤ L)
    (err : |D-L-C*N^2| ≤ C*N^2/2+K*M^2) :
    (L+C*N^2)/2 ≤ D ∧ D ≤ 3*(L+C*N^2)/2 := by
  have h : 2*K*M^2 ≤ L := by
    linarith only [absorb,mul_le_mul_of_nonneg_right hm (mul_nonneg hk hm')]
  constructor <;> linarith only [h,(abs_le.mp err).1,(abs_le.mp err).2]

/-- Square primitive of the limiting contact, before truncation. -/
def gain (a p : ℝ) := a^2*p^3/3-2*a*p^5/15+p^7/63

theorem primitive (a p : ℝ) :
    (∫ x in 0..p, (a*x-x^3/3)^2) = gain a p := by
  have h : ∀ t ∈ uIcc 0 p, HasDerivAt (gain a) ((a*t-t^3/3)^2) t := by
    intro t _
    unfold gain
    convert ((((hasDerivAt_pow 3 t).const_mul (a^2)).div_const 3).sub
      (((hasDerivAt_pow 5 t).const_mul (2*a)).div_const 15)).add
        ((hasDerivAt_pow 7 t).div_const 63) using 1
    norm_num
    ring
  have g : Continuous (fun t : ℝ => (a*t-t^3/3)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (g.intervalIntegrable _ _)]
  simp [gain]

def layer (a p : ℝ) := ∫ t in (0:ℝ)..1, (a*min t p-(min t p)^3/3)^2

theorem layer_integral (a : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    layer a p = gain a p+(1-p)*(a*p-p^3/3)^2 := by
  let f := fun t => (a*min t p-(min t p)^3/3)^2
  have c : Continuous f := by unfold f; fun_prop
  have l : (∫ t in 0..p, f t) = gain a p := by
    rw [← primitive]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.1]
    intro t ht
    simp only [f,min_eq_left ht.2]
  have r : (∫ t in p..1, f t) = ∫ _ in p..1, (a*p-p^3/3)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.2]
    intro t ht
    simp only [f,min_eq_right ht.1]
  change (∫ t in (0:ℝ)..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 p)
    (c.intervalIntegrable p 1),l,r,intervalIntegral.integral_const,smul_eq_mul]

theorem quadratic_factor {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    layer ((1+2*p+3*p^2)/6) p =
      p^2*(18*p^5-63*p^4+56*p^3+350*p^2+350*p+105)/3780 := by
  rw [layer_integral _ hp,gain]
  ring

theorem fifth_factor {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    gain ((1+2*p+3*p^2)/6) 1-layer ((1+2*p+3*p^2)/6) p =
      (1-p)^5*(18*p^2+27*p+11)/3780 := by
  rw [layer_integral _ hp,gain,gain]
  ring

/-- Fifth-order vanishing from the moving interface formula, for
an arc segment of length at most r. The four variable factors all
have modulus bounded by r, including two copies of the arc length. -/
theorem fifth_bound {F k v l P : ℝ → ℝ} {a b M r : ℝ}
    (hab : a < b) (hr : b-a ≤ r) (hm : 0 ≤ M) (cf : ContinuousOn F (Icc a b))
    (dF : ∀ x ∈ Ioo a b, HasDerivAt F (k x*v x*(l x)^2*P x) x)
    (bound : ∀ x ∈ Ioo a b, |k x| ≤ M ∧ |v x| ≤ r ∧ |l x| ≤ r ∧ |P x| ≤ r) :
    |F b-F a| ≤ M*r^5 := by
  have h := sub_pos.mpr hab
  have h' := h.trans_le hr
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope _ _ hab cf dF
  obtain ⟨hk,hv,hl,hp⟩ := bound x hx
  rw [eq_div_iff h.ne'] at eq
  rw [← eq,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos h]
  calc
    _ ≤ M*r*r^2*r*r := by gcongr
    _ = _ := by ring

end Spectral.FullMean
