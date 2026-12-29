import Spectral.Dirichlet

/-! Local orthogonal directions near a Dirichlet endpoint. A rescaled
evaluation at a sufficiently small point is close to a unit vector
orthogonal to every primitive with a larger, prescribed lower cutoff. -/
noncomputable section
open Real Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def increment (a t s : ℝ) : Space :=
  primitive a t - (size a t / size a s) • primitive a s

theorem increment_zero {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : t < s)
    {y : ℝ} (hy : s ≤ y) :
    ⟪increment a t s,primitive a y⟫_ℝ = 0 := by
  rw [increment,inner_sub_left,real_inner_smul_left,
    primitive_inner ha ht.le (hs.le.trans hy),primitive_inner ha (ht.trans hs).le hy]
  change size a t - (size a t / size a s)*size a s = 0
  rw [div_mul_cancel₀ _ (size_pos ha (ht.trans hs)).ne',sub_self]

theorem increment_pt {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : t < s) :
    ⟪increment a t s,primitive a t⟫_ℝ = size a t*(1-size a t/size a s) := by
  rw [increment,inner_sub_left,real_inner_smul_left,real_inner_comm (primitive a t)
    (primitive a s),primitive_inner ha ht.le le_rfl,primitive_inner ha ht.le hs.le]
  change size a t - (size a t / size a s)*size a t = _
  ring

theorem increment_pair {a t s y : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : t < s)
    (hy : s ≤ y) :
    ⟪increment a t s,increment a t y⟫_ℝ = size a t*(1-size a t/size a s) := by
  conv_lhs => rhs; unfold increment
  rw [inner_sub_right,real_inner_smul_right,increment_zero ha ht hs hy,
    increment_pt ha ht hs,mul_zero,sub_zero]

theorem increment_norm {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : t < s) :
    ‖increment a t s‖^2 = size a t*(1-size a t/size a s) := by
  rw [← real_inner_self_eq_norm_sq,increment_pair ha ht hs le_rfl]

theorem small_ratio {a s ε : ℝ} (ha : 0 < a) (hs : 0 < s) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < s ∧ size a t / size a s < ε := by
  have hc : Continuous (size a) := by unfold size; fun_prop
  have h := size_pos ha hs
  obtain ⟨d,hd,hm⟩ := Metric.continuous_iff.mp hc 0 _ (mul_pos he h)
  let t := min d s / 2
  have ht : 0 < t := half_pos (lt_min hd hs)
  have hu : t < min d s := half_lt_self (lt_min hd hs)
  refine ⟨t,ht,hu.trans_le (min_le_right _ _),(div_lt_iff₀ h).mpr ?_⟩
  have htd : t < d := hu.trans_le (min_le_left _ _)
  have hh := hm t (by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using htd)
  simpa only [Real.dist_eq,size_zero,sub_zero,abs_of_pos (size_pos ha ht)] using hh

theorem relative_error {a t s ε : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : t < s)
    (hs' : s ≤ 1) (he : 0 < ε) (hr : size a t/size a s < min (1/2) (ε^2/2)) :
    0 < ‖increment a t s‖ ∧
    ‖increment a t 1 - increment a t s‖ ≤ ε * ‖increment a t s‖ := by
  have hp := size_pos ha ht
  have h₁ := hr.trans_le (min_le_left _ _)
  have h₂ := hr.trans_le (min_le_right _ _)
  have hl : size a t/2 < ‖increment a t s‖^2 := by
    rw [increment_norm ha ht hs]
    linarith only [mul_lt_mul_of_pos_left h₁ hp]
  constructor
  · nlinarith [norm_nonneg (increment a t s)]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real,real_inner_comm,increment_pair ha ht hs hs',
      increment_norm ha ht (hs.trans_le hs'),increment_norm ha ht hs,mul_pow]
    have h₃ := mul_nonneg hp.le (div_nonneg hp.le (size_pos ha zero_lt_one).le)
    have h₄ := mul_le_mul_of_nonneg_left hl.le (sq_nonneg ε)
    linarith only [h₃,h₄,mul_lt_mul_of_pos_left h₂ hp]

def kills (a s : ℝ) (u : Space) : Prop :=
  ∀ y : ℝ, s ≤ y → ⟪u,primitive a y⟫_ℝ = 0

theorem unit_increment {a s ε : ℝ} (ha : 0 < a) (hs : 0 < s) (hs' : s ≤ 1)
    (he : 0 < ε) :
    ∃ (x : Point) (e : Space) (b : ℝ), 0 < x.val ∧ x.val < s ∧
      0 < b ∧ ‖e‖ = 1 ∧ ‖b • vector a x - e‖ ≤ ε ∧ kills a s e ∧
      ∀ u, kills a x.val u → ⟪u,e⟫_ℝ = 0 := by
  obtain ⟨t,ht,hs₁,hz⟩ := small_ratio ha hs
    (show 0 < min (1/2) (ε^2/2) by exact lt_min (by norm_num) (by positivity))
  obtain ⟨hd,hu⟩ := relative_error ha ht hs₁ hs' he hz
  let d := ‖increment a t s‖
  let x : Point := ⟨t,ht.le,hs₁.le.trans hs'⟩
  let e := d⁻¹ • increment a t s
  have hd' : 0 < d := hd
  refine ⟨x,e,d⁻¹ * exp (a*t),ht,hs₁,by positivity,?_,?_,?_,?_⟩
  · unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd'),inv_mul_cancel₀ hd'.ne']
  · rw [bridge ha]
    change ‖(d⁻¹*exp (a*t)) • ((exp (a*t))⁻¹ • increment a t 1) -
      d⁻¹ • increment a t s‖ ≤ ε
    rw [mul_smul,smul_inv_smul₀ (exp_pos _).ne',← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd'),inv_mul_le_iff₀ hd',mul_comm d]
    exact hu
  · intro y hy
    unfold e
    rw [real_inner_smul_left,increment_zero ha ht hs₁ hy,mul_zero]
  · intro u hk
    unfold e increment
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      hk t le_rfl,hk s hs₁.le,mul_zero,sub_zero,mul_zero]

end Spectral.Dirichlet
