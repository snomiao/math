import Spectral.CrossRange
import Spectral.Path

/-! The inverse threshold for a prescribed gap across zero and two
integral identities in the stability expansion. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.CrossGap
open Circle

variable {a r P N t : ℝ} {W : Density}


/-- The required value of the product of the masses, divided by
four times the square of the background parameter. -/
def productRoot (b z : ℝ) := (2+Real.sqrt (4+z^2*b^2))/z^2

private theorem product_root (b : ℝ) (ht : 0 < t) :
    4 ≤ t^2*productRoot b t ∧
    (t*productRoot b t)^2 = b^2 + 4*productRoot b t := by
  have h := Real.sq_sqrt (show 0 ≤ 4+t^2*b^2 by positivity)
  have h' : 2 ≤ Real.sqrt (4+t^2*b^2) := by
    nlinarith [Real.sqrt_nonneg (4+t^2*b^2),sq_nonneg (t*b)]
  unfold productRoot
  constructor
  · rw [mul_div_cancel₀ _ (by positivity : t^2 ≠ 0)]
    linarith only [h']
  · field_simp
    linarith only [h]

theorem width_iff {b d : ℝ} (hd : 0 < d) (ht : 0 < t) :
    width b d < t ↔ productRoot b t < d := by
  have h := product_root b ht
  have he : 0 < t^2*(d+productRoot b t)-4 := by
    linarith only [h.1,mul_pos (sq_pos_of_pos ht) hd]
  rw [width,div_lt_iff₀ hd,← sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_pos ht hd).le,
    Real.sq_sqrt (by positivity)]
  have fact : (t*d)^2 - (b^2+4*d) = (d-productRoot b t)*(t^2*(d+productRoot b t)-4) :=
    by linarith only [h.2]
  rw [← sub_pos,fact,mul_pos_iff_of_pos_right he,sub_pos]

def inverseCost (a s t : ℝ) :=
  Real.sqrt (s^2 + 16*a^2*productRoot (green a 0*s) t)

/-- A prescribed cross-zero gap at a fixed mean has a single
strict cost threshold. No restriction on the sign of s is needed. -/
theorem inverse_iff (ha : 0 < a) (ht : 0 < t) (s r : ℝ) (hr : |s| < r) :
    t ∈ densityGaps a ((r+s)/2) ((r-s)/2) smoothPeriodic ↔ inverseCost a s t < r := by
  have hp : 0 < (r+s)/2 := by linarith only [(abs_lt.mp hr).1]
  have hn : 0 < (r-s)/2 := by linarith only [(abs_lt.mp hr).2]
  have h := (abs_nonneg s).trans_lt hr
  rw [fixed_range ha hp hn _ core_smooth,mem_Ioi,sharp,
    show (r+s)/2-(r-s)/2 = s by ring,
    width_iff (by positivity) ht,
    show 1/(4*a^2)*((r+s)/2)*((r-s)/2) = (r^2-s^2)/(16*a^2) by field_simp; ring,
    lt_div_iff₀ (by positivity),inverseCost,Real.sqrt_lt' h]
  constructor <;> intro he <;> linarith only [he]

def fixedCosts (a s z : ℝ) : Set ℝ :=
  {r | ∃ (W : Density) (x y : ℝ), smoothPeriodic W ∧ changes W ∧
    mass W = s ∧ variation W = r ∧ IsLeast (classical a W) x ∧
    IsLeast (classical a (-W)) y ∧ x+y = z}

theorem inverse_range (ha : 0 < a) (ht : 0 < t) (s : ℝ) :
    fixedCosts a s t = Ioi (inverseCost a s t) := by
  ext r
  have d : (r+s)/2-(r-s)/2 = s := by ring
  have e : (r+s)/2+(r-s)/2 = r := by ring
  constructor
  · rintro ⟨W,x,y,hw,hs,hm,hv,hx,hy,hz⟩
    have hr := strict_mean hs
    rw [hm,hv] at hr
    exact (inverse_iff ha ht s r hr).mp
      ⟨W,x,y,hw,hs,hm.trans d.symm,hv.trans e.symm,hx,hy,hz⟩
  · intro h
    have bound : |s| ≤ inverseCost a s t := by
      unfold inverseCost
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      unfold productRoot
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨W,x,y,hw,hs,hm,hv,hx,hy,hz⟩ :=
      (inverse_iff ha ht s r (bound.trans_lt h)).mpr h
    exact ⟨W,x,y,hw,hs,hm.trans d,hv.trans e,hx,hy,hz⟩

section Variance

variable (μ : Measure Point) [IsProbabilityMeasure μ]

/-- Kernel height lost by separating the two sites. -/
def loss (a : ℝ) (x y : Point) := green a 0 - ⟪kernel a x,kernel a y⟫_ℝ

private theorem integrable_c {H : Type*} [NormedAddCommGroup H] {f : Point → H}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem loss_row (ha : 0 < a) (x : Point) :
    (∫ y, loss a x y ∂μ) = green a 0 - ⟪kernel a x,∫ y, kernel a y ∂μ⟫_ℝ := by
  have hi : Integrable (fun y => ⟪kernel a x,kernel a y⟫_ℝ) μ :=
    integrable_c μ (continuous_const.inner (continuous_kernel ha))
  simp only [loss]
  rw [integral_sub (integrable_const _) hi,integral_inner (integrable_c μ (continuous_kernel ha))]
  simp

/-- Exact squared displacement of the mean evaluation vector. -/
theorem kernel_variance (ha : 0 < a) (p : Point) :
    ‖(∫ x, kernel a x ∂μ) - kernel a p‖^2 =
    2*(∫ x, loss a p x ∂μ) - ∫ x, ∫ y, loss a x y ∂μ ∂μ := by
  have hi := integrable_c μ (continuous_kernel ha)
  let u := ∫ y, kernel a y ∂μ
  have hj : Integrable (fun x => ⟪u,kernel a x⟫_ℝ) μ :=
    integrable_c μ (continuous_const.inner (continuous_kernel ha))
  have h : (∫ x, ∫ y, loss a x y ∂μ ∂μ) = green a 0 - ⟪u,u⟫_ℝ := by
    have row (x : Point) : (∫ y, loss a x y ∂μ) = green a 0 - ⟪u,kernel a x⟫_ℝ :=
      (loss_row μ ha x).trans (congrArg (green a 0 - ·) (real_inner_comm u (kernel a x)))
    simp_rw [row]
    rw [integral_sub (integrable_const _) hj,← integral_inner hi]
    simp [u]
  rw [h,loss_row μ ha p,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,kernel_diag ha,real_inner_comm (kernel a p)]
  unfold u
  ring

private theorem row_cont {F : Point → Point → ℝ}
    (hF : Continuous (Function.uncurry F)) : Continuous (fun x => ∫ y, F x y ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ

/-- Integrate a mixed difference estimate against independent copies. -/
theorem pair_bound (f r : Point → ℝ) (F : Point → Point → ℝ) {C : ℝ}
    (hf : Continuous f) (hr : Continuous r) (hF : Continuous (Function.uncurry F))
    (h : ∀ x y, |F x y - f x - f y| ≤ C*r x*r y) :
    |(∫ x, ∫ y, F x y ∂μ ∂μ) - 2*(∫ x, f x ∂μ)| ≤ C*(∫ x, r x ∂μ)^2 := by
  have hi := integrable_c μ hf
  have hj := integrable_c μ hr
  have row (x : Point) :
      |(∫ y, F x y ∂μ) - f x - (∫ y, f y ∂μ)| ≤ C*r x*(∫ y, r y ∂μ) := by
    have hk : Integrable (F x) μ :=
      integrable_c μ (hF.comp (continuous_const.prodMk continuous_id))
    have hleft : (∫ y, F x y - f x - f y ∂μ) =
        (∫ y, F x y ∂μ) - f x - (∫ y, f y ∂μ) := by
      rw [integral_sub (f := fun y => F x y - f x)
        (hk.sub (integrable_const (f x))) hi,integral_sub hk (integrable_const _)]
      simp
    rw [← hleft,← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      ((hk.sub (integrable_const (f x))).sub hi).abs (hj.const_mul (C*r x)) (h x))
  have hk := integrable_c μ (row_cont μ hF)
  have hleft : (∫ x, (∫ y, F x y ∂μ) - f x - (∫ y, f y ∂μ) ∂μ) =
      (∫ x, ∫ y, F x y ∂μ ∂μ) - 2*(∫ y, f y ∂μ) := by
    rw [integral_sub (f := fun x => (∫ y, F x y ∂μ) - f x)
      (hk.sub hi) (integrable_const _),integral_sub hk hi]
    simp
    ring
  have hright : (∫ x, C*r x*(∫ y, r y ∂μ) ∂μ) = C*(∫ x, r x ∂μ)^2 := by
    rw [integral_mul_const,integral_const_mul]
    ring
  rw [← hleft,← hright]
  exact abs_integral_le_integral_abs.trans (integral_mono
    ((hk.sub hi).sub (integrable_const _)).abs ((hj.const_mul C).mul_const _) row)

set_option maxHeartbeats 650000 in
/-- Cancellation between the first variation and the squared norm
term. The hypothesis is the mixed difference estimate on the profile
after subtracting the multiple c of the Green loss. -/
theorem cancel (ha : 0 < a) (p : Point) (f r : Point → ℝ) (F : Point → Point → ℝ)
    {C c : ℝ} (hf : Continuous f) (hr : Continuous r)
    (hF : Continuous (Function.uncurry F))
    (h : ∀ x y, |(F x y-c*loss a x y) - (f x-c*loss a p x) -
      (f y-c*loss a p y)| ≤ C*r x*r y) :
    |(∫ x, ∫ y, F x y ∂μ ∂μ) - 2*(∫ x, f x ∂μ)
      + c*‖(∫ x, kernel a x ∂μ)-kernel a p‖^2| ≤ C*(∫ x, r x ∂μ)^2 := by
  have hc := continuous_kernel ha
  have hL : Continuous (Function.uncurry (loss a)) :=
    continuous_const.sub ((hc.comp continuous_fst).inner (hc.comp continuous_snd))
  have hl (x : Point) : Continuous (loss a x) :=
    continuous_const.sub (continuous_const.inner hc)
  have cmp := pair_bound μ (fun x => f x-c*loss a p x) r (fun x y => F x y-c*loss a x y)
    (hf.sub (continuous_const.mul (hl p))) hr
    (hF.sub (continuous_const.mul hL)) h
  have spread (x : Point) : (∫ y, F x y-c*loss a x y ∂μ) =
      (∫ y, F x y ∂μ)-c*(∫ y, loss a x y ∂μ) := by
    have hi : Integrable (F x) μ :=
      integrable_c μ (hF.comp (continuous_const.prodMk continuous_id))
    rw [integral_sub hi ((integrable_c μ (hl x)).const_mul c),integral_const_mul]
  simp_rw [spread] at cmp
  rw [integral_sub (integrable_c μ (row_cont μ hF))
    ((integrable_c μ (row_cont μ hL)).const_mul c),
    integral_sub (integrable_c μ hf) ((integrable_c μ (hl p)).const_mul c),
    integral_const_mul,integral_const_mul] at cmp
  rw [kernel_variance μ ha p,abs_le]
  rw [abs_le] at cmp
  constructor <;> linarith only [cmp.1,cmp.2]

end Variance

end Spectral.CrossGap
