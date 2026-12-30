import Spectral.CrossGap
import Spectral.Exponent

/-! Simultaneous smooth recovery of both periodic edges, with exact
positive and negative masses and classical level counting. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.CrossGap
open Circle

variable {a t P N : ℝ} {W : Density}

lemma scaled_first (ha : 0 < a) (h : IsLeast (classical a W) t) :
    first a (t • W) := by
  have ht : 0 < t := h.1.1
  have scale (z : ℝ) : z ∈ classical a (t • W) ↔ z*t ∈ classical a W := by
    have eq (x : Point) (u : ℝ → ℝ) :
        z*((t • W) x*u x) = z*t*(W x*u x) := by
      change z*((t*W x)*u x) = _
      ring
    simp only [classical,mem_setOf,eq,mul_pos_iff_of_pos_right ht]
  unfold first
  rw [← spectrum_eq ha]
  refine ⟨(scale 1).mpr (by simpa using h.1),?_⟩
  intro z hz
  exact le_of_mul_le_mul_right (by simpa using h.2 ((scale z).mp hz) : 1*t ≤ z*t) ht

theorem strict_edge (ha : 0 < a) (hw : changes W)
    (hm : mass W = P-N) (hv : variation W = P+N)
    (h : IsLeast (classical a W) t) :
    edge (green a 0*(P-N)) ((1/(4*a^2))*P*N) < t := by
  have ht : 0 < t := h.1.1
  obtain ⟨y,hy⟩ := hw.2
  have hp : 0 < P := by
    linarith only [mass_split W,variation_split W,hm,hv,mass_positive hw.1]
  have hn : 0 < N := by
    linarith only [mass_split W,variation_split W,hm,hv,
      mass_positive (W := -W) ⟨y,neg_pos.mpr hy⟩]
  have h₁ := mass_split (t • W)
  have h₂ := variation_split (t • W)
  rw [mass_mul,hm] at h₁
  rw [variation_mul,abs_of_pos ht,hv] at h₂
  have he := strict_score ha _ (changes_mul hw ht) (scaled_first ha h)
  have ep : mass (positive (t • W)) = t*P := by linarith only [h₁,h₂]
  have en : mass (positive (-(t • W))) = t*N := by linarith only [h₁,h₂]
  rw [score,ep,en,green_det ha] at he
  apply edge_lt (by positivity) ht
  linarith only [he]

/-- A single radius works for all narrower pairs of unit spikes. -/
lemma edge_approx (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    {x y : Point} (hxy : |x.val-y.val| = 1/2)
    (ht : edge (green a 0*(P-N)) ((1/(4*a^2))*P*N) < t) :
    ∃ δ > 0, ∀ {r : ℝ} {V Z : Density}, r ≤ δ → Spike x r 1 V → Spike y r 1 Z →
      ∃ z < t, IsLeast (classical a (P • V + (-N) • Z)) z := by
  have hd : 0 < 1/(4*a^2)*P*N := by positivity
  have ht' := (edge_data hd _).1.trans ht
  have he : 1 < score (green a 0) (green a (1/2)) (t*P) (t*N) := by
    have h := mul_pos (sub_pos.mpr ht) (edge_sign (b := green a 0*(P-N)) hd ht')
    rw [score,green_det ha]
    linarith only [h,(edge_data hd (green a 0*(P-N))).2]
  have hxy' := (kernel_inner ha x y).trans (congrArg (green a) hxy)
  obtain ⟨u,hu⟩ := pair_witness _ _ ((green_min ha 0).1.trans_le (green_min ha 0).2)
    (by rw [green_det ha]; positivity) (mul_pos ht' hn)
    (kernel_diag ha x) (kernel_diag ha y) hxy' he
  let F (s : Point) := ⟪u,kernel a s⟫_ℝ^2
  have hf : Continuous F := (continuous_const.inner (continuous_kernel ha)).pow 2
  change ⟪u,u⟫_ℝ < t*P*F x - t*N*F y at hu
  let ε := (t*P*F x - t*N*F y - ⟪u,u⟫_ℝ)/(2*t*(P+N))
  have heps : 0 < ε := div_pos (sub_pos.mpr hu) (by positivity)
  obtain ⟨d₁,h₁,l₁⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) ε heps
  obtain ⟨d₂,h₂,l₂⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := y)) ε heps
  refine ⟨min d₁ d₂,lt_min h₁ h₂,?_⟩
  intro r V Z hr hV hZ
  have low : F x - ε ≤ test (kernel a) volume V u :=
    (hV.average F hf (ε := ε) fun z hz => by
      rw [← Real.dist_eq]
      exact l₁ (hz.trans_le (hr.trans (min_le_left _ _)))).1
  have high : test (kernel a) volume Z u ≤ F y + ε :=
    (hZ.average F hf (ε := ε) fun z hz => by
      rw [← Real.dist_eq]
      exact l₂ (hz.trans_le (hr.trans (min_le_right _ _)))).2
  have eq : ε * (2*t*(P+N)) = t*P*F x - t*N*F y - ⟪u,u⟫_ℝ :=
    div_mul_cancel₀ _ (by positivity)
  let U := P • V + (-N) • Z
  have gt : ⟪u,u⟫_ℝ < t*test (kernel a) volume U u := by
    unfold U
    rw [test_lin ha]
    linarith only [hu,eq,mul_le_mul_of_nonneg_left low (mul_pos ht' hp).le,
      mul_le_mul_of_nonneg_left high (mul_pos ht' hn).le]
  have q : 1 < t*level (kernel a) volume U := by
    by_contra! bad
    have bound := mul_le_mul_of_nonneg_left
      (test_le_level _ volume (continuous_kernel ha) U u) ht'.le
    rw [← mul_assoc] at bound
    exact gt.not_ge (bound.trans (mul_le_of_le_one_left real_inner_self_nonneg bad))
  have hl := pos_of_mul_pos_right (zero_lt_one.trans q) ht'.le
  refine ⟨_,(div_lt_iff₀ hl).mpr q,?_⟩
  rw [spectrum_eq ha]
  exact principal _ _ (continuous_kernel ha) U hl

def densityGaps (a P N : ℝ) (C : Density → Prop) : Set ℝ :=
  {z | ∃ (V : Density) (t u : ℝ), C V ∧ changes V ∧ mass V = P-N ∧
    variation V = P+N ∧ IsLeast (classical a V) t ∧ IsLeast (classical a (-V)) u ∧ t+u = z}

theorem strict_width {z : ℝ} {C : Density → Prop} (ha : 0 < a)
    (h : z ∈ densityGaps a P N C) : sharp a P N < z := by
  obtain ⟨V,t,u,_,hw,hm,hv,ht,hu,rfl⟩ := h
  have h₁ := strict_edge ha hw hm hv ht
  have h₂ := strict_edge ha (changes_flip hw)
    (show mass (-V) = N-P by rw [mass_neg,hm]; ring)
    (show variation (-V) = N+P by rw [variation_neg,hv,add_comm]) hu
  rw [show green a 0*(N-P) = -(green a 0*(P-N)) by ring,
      show 1/(4*a^2)*N*P = 1/(4*a^2)*P*N by ring] at h₂
  rw [sharp,← edge_add]
  exact add_lt_add h₁ h₂

theorem approximate (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    {ε : ℝ} (hε : 0 < ε) (C : Density → Prop) (hC : ∀ W, smoothCore W → C W) :
    ∃ z ∈ densityGaps a P N C, z < sharp a P N + ε := by
  let b := green a 0*(P-N)
  let d := 1/(4*a^2)*P*N
  have hxy : |east.val-west.val| = 1/2 := by norm_num [east,west]
  have hyx : |west.val-east.val| = 1/2 := by rw [abs_sub_comm,hxy]
  obtain ⟨r₁,h₁,f⟩ := edge_approx ha hp hn hxy
    (lt_add_of_pos_right (edge b d) (half_pos hε))
  obtain ⟨r₂,h₂,g⟩ := edge_approx ha hn hp hyx (t := edge (-b) d + ε/2)
    (by rw [show green a 0*(N-P) = -b by unfold b; ring,
            show 1/(4*a^2)*N*P = d by unfold d; ring]
        exact lt_add_of_pos_right _ (half_pos hε))
  let r := min (1/4) (min r₁ r₂)
  have hr : 0 < r := lt_min (by norm_num) (lt_min h₁ h₂)
  have hq : r ≤ 1/4 := min_le_left _ _
  obtain ⟨V,hV⟩ := spike_exists east (by norm_num [east]) (by norm_num [east]) hr zero_lt_one
  obtain ⟨Z,hZ⟩ := spike_exists west (by norm_num [west]) (by norm_num [west]) hr zero_lt_one
  obtain ⟨t,ht,et⟩ := f ((min_le_right _ _).trans (min_le_left _ _)) hV hZ
  obtain ⟨u,hu,eu⟩ := g ((min_le_right _ _).trans (min_le_right _ _)) hZ hV
  let U := P • V + (-N) • Z
  have fl : -U = N • Z + (-P) • V := by simp [U]
  rw [← fl] at eu
  have formula (x : Point) : U x = P*V x - N*Z x := by
    change P*V x + -N*Z x = _
    ring
  have signs : changes U := by
    constructor
    · refine ⟨east,?_⟩
      rw [formula,hZ.zero _ (by rw [antipodes]; linarith),mul_zero,sub_zero]
      exact mul_pos hp (zero_lt_one.trans hV.peak)
    · refine ⟨west,?_⟩
      rw [formula,hV.zero _ (by rw [dist_comm,antipodes]; linarith),mul_zero,zero_sub]
      exact neg_neg_of_pos (mul_pos hn (zero_lt_one.trans hZ.peak))
  have var : variation U = P+N := by
    have e (x : Point) : |U x| = (P • V + N • Z) x := by
      rw [formula]
      change _ = P*V x + N*Z x
      by_cases hx : r ≤ dist x east
      · rw [hV.zero _ hx,mul_zero,zero_sub,zero_add,abs_neg,
          abs_of_nonneg (mul_nonneg hn.le (hZ.nonneg x))]
      have hz : r ≤ dist x west := by
        have tri := dist_triangle east x west
        rw [antipodes,dist_comm east x] at tri
        linarith
      rw [hZ.zero _ hz,mul_zero,sub_zero,add_zero,
        abs_of_nonneg (mul_nonneg hp.le (hV.nonneg x))]
    unfold variation
    simp_rw [e]
    change mass (P • V + N • Z) = _
    rw [mass_lin,hV.unit,hZ.unit,mul_one,mul_one]
  refine ⟨_,⟨U,t,u,hC _ ((hV.regular.smul _).add (hZ.regular.smul _)),
    signs,?_,var,et,eu,rfl⟩,?_⟩
  · unfold U
    rw [mass_lin,hV.unit,hZ.unit]
    ring
  · change t+u < width b d + ε
    rw [← edge_add]
    linarith only [ht,hu]

theorem smooth_gap (ha : 0 < a) (hp : 0 < P) (hn : 0 < N) :
    IsGLB (densityGaps a P N smoothPeriodic) (sharp a P N) ∧
    sharp a P N ∉ densityGaps a P N smoothPeriodic := by
  refine ⟨⟨fun _ h => (strict_width ha h).le,?_⟩,fun h => (strict_width ha h).false⟩
  intro y hy
  by_contra! bad
  obtain ⟨z,hz,e⟩ := approximate ha hp hn (sub_pos.mpr bad) smoothPeriodic core_smooth
  linarith only [hy hz,e]

end Spectral.CrossGap
