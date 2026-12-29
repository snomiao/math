import Spectral.Compact

/-! The first positive weak eigenvalue for weights tested against a
continuous family of evaluation vectors. No spectral existence hypothesis
enters the equivalence with a Rayleigh level. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (K : X → H) (μ : Measure X) [IsFiniteMeasure μ]

def mixed (W : C(X, ℝ)) (u v : H) :=
  ∫ x, W x * ⟪u,K x⟫_ℝ * ⟪v,K x⟫_ℝ ∂μ

def eigenvalues (W : C(X, ℝ)) : Set ℝ :=
  {t | 0 < t ∧ ∃ u : H, u ≠ 0 ∧ ∀ v : H, ⟪u,v⟫_ℝ = t * mixed K μ W u v}

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem mixed_diag (W : C(X, ℝ)) (u : H) : mixed K μ W u u = test K μ W u := by
  simp only [mixed,test,sq,mul_assoc]

theorem test_expand (hK : Continuous K) (W : C(X, ℝ)) (u v : H) (t : ℝ) :
    test K μ W (u+t • v) =
      test K μ W u + 2*t*mixed K μ W u v + t^2 * test K μ W v := by
  have hi {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  unfold test mixed
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    ← integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_add_left,real_inner_smul_left]
  ring

theorem equality_test (hK : Continuous K) (W : C(X, ℝ)) (r : ℝ)
    (hub : ∀ v : H, test K μ W v ≤ r*⟪v,v⟫_ℝ) (u : H)
    (hu : test K μ W u = r*⟪u,u⟫_ℝ) (v : H) :
    mixed K μ W u v = r*⟪u,v⟫_ℝ := by
  by_contra h
  have e := strict_cap (s := (0 : ℝ)) (A := 0)
    (c := test K μ W v-r*⟪v,v⟫_ℝ) (sub_ne_zero.mpr h)
  apply (lt_irrefl (0 : ℝ))
  apply e
  intro t
  have h₁ := hub (u+t • v)
  rw [test_expand K μ hK, hu] at h₁
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u v] at h₁
  linarith only [h₁]

variable [CompleteSpace H]

theorem top_equation (hK : Continuous K) (W : C(X, ℝ)) (hp : 0 < level K μ W) :
    ∃ u : H, u ≠ 0 ∧ test K μ W u = level K μ W ∧
        ∀ v, mixed K μ W u v = level K μ W * ⟪u,v⟫_ℝ := by
  obtain ⟨u,hu,e⟩ := level_attained K μ hK W
  have he : u ≠ 0 := by
    intro h
    have : 0 = level K μ W := by simpa [h,test] using e
    exact hp.ne this
  refine ⟨u,he,e,equality_test K μ hK W _ (test_le_level K μ hK W) u ?_⟩
  refine le_antisymm (test_le_level K μ hK W u) ?_
  rw [real_inner_self_eq_norm_sq,e]
  exact mul_le_of_le_one_right hp.le (by nlinarith [norm_nonneg u])

theorem principal (hK : Continuous K) (W : C(X, ℝ)) (hp : 0 < level K μ W) :
    IsLeast (eigenvalues K μ W) (1 / level K μ W) := by
  obtain ⟨u,hu,_,h⟩ := top_equation K μ hK W hp
  constructor
  · refine ⟨by positivity,u,hu,fun v => ?_⟩
    rw [h]
    field_simp
  · rintro t ⟨ht,v,hv,hv'⟩
    have e := hv' v
    rw [mixed_diag] at e
    have top := mul_le_mul_of_nonneg_left (test_le_level K μ hK W v) ht.le
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ (real_inner_self_pos.mpr hv)
    linarith only [e,top]

theorem principal_iff (hK : Continuous K) (W : C(X, ℝ)) :
    IsLeast (eigenvalues K μ W) 1 ↔ level K μ W = 1 := by
  constructor
  · intro h
    obtain ⟨_,u,hu,he⟩ := h.1
    have e := he u
    rw [one_mul, mixed_diag] at e
    have hp : 0 < level K μ W := by
      have hy := test_le_level K μ hK W u
      have hx := real_inner_self_pos.mpr hu
      apply pos_of_mul_pos_left (hx.trans_le (e.trans_le hy)) hx.le
    have hh := (principal K μ hK W hp).unique h
    simpa using ((div_eq_iff hp.ne').mp hh).symm
  · intro h
    simpa [h] using principal K μ hK W (show 0 < level K μ W by rw [h]; norm_num)

end Spectral
