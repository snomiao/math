import Spectral.Minmax

/-! Restriction of a continuous compact family of evaluations to an
orthogonal complement. This constructs the next positive mode using
an attained maximum and the weak equation in the smaller space. -/
noncomputable section
open Set Module Submodule MeasureTheory
open scoped InnerProductSpace
namespace Spectral
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (K : X → H) (μ : Measure X) [IsFiniteMeasure μ] (W : C(X, ℝ))

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem mixed_comm (u v : H) : mixed K μ W u v = mixed K μ W v u := by
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem mixed_add (hK : Continuous K) (u v z : H) :
    mixed K μ W u (v+z) = mixed K μ W u v + mixed K μ W u z := by
  have hi (y : H) : Integrable (fun x => W x * ⟪u,K x⟫_ℝ * ⟪y,K x⟫_ℝ) μ := by
    have h : Continuous (fun x => W x * ⟪u,K x⟫_ℝ * ⟪y,K x⟫_ℝ) := by fun_prop
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold mixed
  rw [← integral_add (hi v) (hi z)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_add_left,mul_add]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem mixed_smul (u v : H) (t : ℝ) :
    mixed K μ W u (t • v) = t * mixed K μ W u v := by
  unfold mixed
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_left]
  ring

def eigenform (r : ℝ) (u : H) : Prop := ∀ v, mixed K μ W u v = r * ⟪u,v⟫_ℝ

def modes (P : ℝ → Prop) : Submodule ℝ H :=
  span ℝ {u | ∃ r, P r ∧ eigenform K μ W r u}

def reduces (S : Submodule ℝ H) : Prop :=
  ∀ u ∈ S, ∀ v ∈ Sᗮ, mixed K μ W u v = 0

theorem all_stronger (hK : Continuous K) (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (hr : reduces K μ W S) (b : ℝ)
    (hb : ∀ u ∈ Sᗮ, test K μ W u ≤ b*⟪u,u⟫_ℝ) :
    modes K μ W (fun r => b < r) ≤ S := by
  apply span_le.mpr
  rintro u ⟨r,h,he⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_add_mem_mem_orthogonal (K := S) u
  have hyz : y = 0 := by
    by_contra hn
    have e := he y
    rw [mixed_comm, mixed_add K μ W hK,mixed_comm K μ W y x,hr x hx y hy,zero_add,
      mixed_diag,inner_add_left,(S.mem_orthogonal _).mp hy x hx,zero_add] at e
    have t := hb y hy
    rw [e] at t
    exact (mul_lt_mul_of_pos_right h (real_inner_self_pos.mpr hn)).not_ge t
  rwa [hyz,add_zero]

variable [CompleteSpace H]

def compress (S : Submodule ℝ H) : X → Sᗮ := fun x => Sᗮ.orthogonalProjection (K x)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem compress_continuous (hK : Continuous K) (S : Submodule ℝ H) :
    Continuous (compress K S) := Sᗮ.orthogonalProjection.continuous.comp hK

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem compress_mixed (S : Submodule ℝ H) (u v : Sᗮ) :
    mixed (compress K S) μ W u v = mixed K μ W u.val v.val := by
  simp only [mixed,compress,Submodule.inner_orthogonalProjection_eq_of_mem_left]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem compress_test (S : Submodule ℝ H) (u : Sᗮ) :
    test (compress K S) μ W u = test K μ W u.val := by
  simp only [test,compress,Submodule.inner_orthogonalProjection_eq_of_mem_left]

theorem complement_bound (hK : Continuous K) (S : Submodule ℝ H) :
    ∀ u ∈ Sᗮ, test K μ W u ≤ level (compress K S) μ W * ⟪u,u⟫_ℝ := by
  intro u hu
  have h := test_le_level _ μ (compress_continuous K hK S) W (⟨u,hu⟩ : Sᗮ)
  rw [compress_test,Submodule.coe_inner] at h
  exact h

theorem next_mode (hK : Continuous K) (S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (hr : reduces K μ W S) (hp : 0 < level (compress K S) μ W) :
    ∃ u ∈ Sᗮ, u ≠ 0 ∧ eigenform K μ W (level (compress K S) μ W) u := by
  obtain ⟨u,hu,_,he⟩ := top_equation _ μ (compress_continuous K hK S) W hp
  refine ⟨u.val,u.property,fun h => hu (Subtype.ext h),?_⟩
  intro v
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_add_mem_mem_orthogonal (K := S) v
  have h := he ⟨y,hy⟩
  rw [compress_mixed,Submodule.coe_inner] at h
  rw [mixed_add K μ W hK,mixed_comm K μ W u.val x,hr x hx _ u.property,
    inner_add_right,(S.mem_orthogonal' _).mp u.property x hx,zero_add,zero_add]
  exact h

theorem complement_positive (hK : Continuous K) (S : Submodule ℝ H)
    [FiniteDimensional ℝ S] {n : ℕ} (hd : finrank ℝ S ≤ n)
    (hp : 0 < rho (test K μ W) n) : 0 < level (compress K S) μ W := by
  by_contra! h
  apply hp.not_ge
  exact rho_upper ⟨le_rfl,S,inferInstance,hd,fun u hu =>
    (complement_bound K μ W hK S u hu).trans
      (mul_le_mul_of_nonneg_right h real_inner_self_nonneg)⟩

end Spectral
