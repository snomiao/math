import Spectral.Principal
import Spectral.Rows

/-! Signed continuous densities cannot attain the periodic minimum.
The strict inequality follows directly from domination by two evaluations,
since a nonempty open interval cannot be supported on antipodes. -/
noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace Spectral.Circle

abbrev Density := C(Point, ℝ)
def mass (W : Density) : ℝ := ∫ x, W x
def variation (W : Density) : ℝ := ∫ x, |W x|
def changes (W : Density) : Prop := (∃ x, 0 < W x) ∧ ∃ y, W y < 0
def first (a : ℝ) (W : Density) : Prop := IsLeast (eigenvalues (kernel a) volume W) 1
def phase (a s : ℝ) :=
  if green a 0 * s < 1 then radius (green a 0) (1/(4*a^2)) s else s

def positive (W : Density) : Density :=
  ⟨fun x => max (W x) 0, W.continuous.max continuous_const⟩

theorem split (W : Density) (x : Point) : positive W x - positive (-W) x = W x := by
  change max (W x) 0 - max (-W x) 0 = W x
  rcases le_total 0 (W x) with h|h
  · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [max_eq_right h,max_eq_left (by linarith),zero_sub,neg_neg]

theorem mass_split (W : Density) : mass (positive W)-mass (positive (-W)) = mass W := by
  unfold mass
  rw [← integral_sub (point_integrable (positive W).continuous)
    (point_integrable (positive (-W)).continuous)]
  simp only [split]

theorem variation_split (W : Density) :
    mass (positive W)+mass (positive (-W)) = variation W := by
  unfold mass variation
  rw [← integral_add (point_integrable (positive W).continuous)
    (point_integrable (positive (-W)).continuous)]
  apply integral_congr_ae
  filter_upwards with x
  change max (W x) 0 + max (-W x) 0 = |W x|
  rcases le_total 0 (W x) with h|h
  · rw [max_eq_left h,max_eq_right (by linarith),abs_of_nonneg h,add_zero]
  · rw [max_eq_right h,max_eq_left (by linarith),abs_of_nonpos h,zero_add]

theorem mass_positive {W : Density} (h : ∃ x, 0 < W x) : 0 < mass (positive W) := by
  letI := open_positive
  obtain ⟨x,hx⟩ := h
  exact integral_pos_of_integrable_nonneg_nonzero (positive W).continuous
    (point_integrable (positive W).continuous) (fun y => le_max_right _ _)
    (x := x) (hx.trans_le (le_max_left (W x) 0)).ne'

theorem away {W : Density} (h : ∃ x, 0 < W x) (y : Point) :
    ∃ x, 0 < W x ∧ |x.val-y.val| ≠ 1/2 := by
  letI := open_positive
  let U := {x : Point | 0 < W x}
  have hU : IsOpen U := isOpen_lt continuous_const W.continuous
  by_contra! hn
  have sub : Subtype.val '' U ⊆ ({y.val+1/2,y.val-1/2} : Set ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    have e := hn x hx
    rcases le_total y.val x.val with hl|hl
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at e
      exact Or.inl (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at e
      exact Or.inr (mem_singleton_iff.mpr (by linarith))
  have hv := hU.measure_ne_zero volume h
  rw [unitInterval.volume_apply] at hv
  exact hv (measure_mono_null sub ((Set.finite_singleton _).insert _ |>.measure_zero _))

theorem green_strict {a t : ℝ} (ha : 0 < a) (ht : t ≠ 1/2) :
    green a (1/2) < green a t := by
  have hs : 0 < sinh (a/2) := sinh_pos_iff.mpr (by positivity)
  unfold green
  rw [sub_self,mul_zero,cosh_zero]
  exact div_lt_div_of_pos_right
    (one_lt_cosh.mpr (mul_ne_zero ha.ne' (sub_ne_zero.mpr ht.symm))) (by positivity)

theorem strict_score {a : ℝ} (ha : 0 < a) (W : Density) (hw : changes W)
    (h : first a W) :
    1 < score (green a 0) (green a (1/2)) (mass (positive W)) (mass (positive (-W))) := by
  letI := open_positive
  let g := green a 0
  let d := green a (1/2)
  let P := mass (positive W)
  let N := mass (positive (-W))
  have hp : 0 < P := mass_positive hw.1
  obtain ⟨b,hb⟩ := hw.2
  have hn : 0 < N := mass_positive ⟨b,neg_pos.mpr hb⟩
  have hd : 0 < d := (green_min ha 0).1
  have hg : 0 < g := hd.trans_le (green_min ha 0).2
  have hc := continuous_kernel ha
  have he := (principal_iff _ _ hc W).mp h
  obtain ⟨_,u,hu,eq⟩ := dominant_of_level _ _ hc W he
  let F := fun x => ⟪u,kernel a x⟫_ℝ^2
  have hf : Continuous F := (continuous_const.inner hc).pow 2
  obtain ⟨y,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  let E := ⟪u,u⟫_ℝ
  let L := E + N*F y
  have hl : 0 < L := add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu)
    (mul_nonneg hn.le (sq_nonneg _))
  by_contra! bad
  change score g d P N ≤ 1 at bad
  unfold score at bad
  have hpos : 0 < 1+N*g := by positivity
  have bound (x : Point) :
      P*F x ≤ L ∧ (|x.val-y.val| ≠ 1/2 → P*F x < L) := by
    let c := green a |x.val-y.val|
    have hlc : d ≤ c := (green_min ha _).2
    have h₁ := evaluation_bound u (kernel a x) (kernel a y) N g c (kernel_diag ha x)
      (kernel_diag ha y) (kernel_inner ha x y) hg hn.le
    change (1+N*g)*F x ≤ (g+N*(g^2-c^2))*L at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
    have h₃ : P*(g+N*(g^2-d^2)) ≤ 1+N*g := by linarith only [bad]
    have h₄ := mul_le_mul_of_nonneg_right h₃ hl.le
    constructor
    · apply le_of_mul_le_mul_left _ hpos
      have t : 0 ≤ c^2-d^2 := by nlinarith
      linarith only [h₂,h₄,mul_nonneg (mul_nonneg (mul_nonneg hp.le hn.le) hl.le) t]
    · intro hx
      apply lt_of_mul_lt_mul_left _ hpos.le
      have hec : d < c := green_strict ha hx
      have t : 0 < c^2-d^2 := by nlinarith
      linarith only [h₂,h₄,mul_pos (mul_pos (mul_pos hp hn) hl) t]
  let R := fun x => L * positive W x - (P * F y) * positive (-W) x - P * (W x*F x)
  have hr : Continuous R := by
    unfold R
    exact ((continuous_const.mul (positive W).continuous).sub
      (continuous_const.mul (positive (-W)).continuous)).sub
        (continuous_const.mul (W.continuous.mul hf))
  have hnn : 0 ≤ R := by
    intro x
    change (0 : ℝ) ≤ R x
    have hp' : 0 ≤ positive W x := le_max_right _ _
    have hn' : 0 ≤ positive (-W) x := le_max_right _ _
    have low : F y ≤ F x := hmin (mem_univ x)
    unfold R
    rw [← split W x]
    linarith only [mul_le_mul_of_nonneg_left (bound x).1 hp',
      mul_nonneg (mul_nonneg hp.le hn') (sub_nonneg.mpr low)]
  obtain ⟨x,hx,ne⟩ := away hw.1 y
  have hx' : 0 < R x := by
    have hx₁ : positive W x = W x := max_eq_left hx.le
    have hx₂ : positive (-W) x = 0 := max_eq_right (neg_nonpos.mpr hx.le)
    unfold R
    rw [hx₁,hx₂]
    linarith only [mul_lt_mul_of_pos_right ((bound x).2 ne) hx]
  have hi := integral_pos_of_integrable_nonneg_nonzero hr (point_integrable hr) hnn hx'.ne'
  unfold R at hi
  rw [integral_sub (point_integrable (by fun_prop)) (point_integrable (by fun_prop)),
    integral_sub (point_integrable (by fun_prop)) (point_integrable (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change 0 < L*P-P*F y*N-P*test (kernel a) volume W u at hi
  rw [← eq] at hi
  unfold L E at hi
  linarith

theorem strict_cost {a : ℝ} (ha : 0 < a) (W : Density) (hw : changes W)
    (h : first a W) : phase a (mass W) < variation W := by
  have hp := mass_positive hw.1
  obtain ⟨y,hy⟩ := hw.2
  have hn := mass_positive (W := -W) ⟨y,neg_pos.mpr hy⟩
  have ms := mass_split W
  have vs := variation_split W
  unfold phase
  split_ifs with low
  · have hc := strict_score ha W hw h
    unfold score at hc
    rw [green_det ha,ms] at hc
    have hd : 0 < 1/(4*a^2) := by positivity
    unfold radius
    apply (Real.sqrt_lt' (show 0 < variation W by linarith)).mpr
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hd,← vs,← ms]
    rw [← ms] at hc
    linarith only [hc]
  · linarith

end Spectral.Circle
