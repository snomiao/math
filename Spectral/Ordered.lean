import Spectral.Compression

/-! Finite spectral counts for positive Rayleigh levels. The spaces
spanned by eigenvectors strictly above and at or above the cutoff
implement counting with multiplicity. -/
noncomputable section
open Set Module Submodule MeasureTheory
open scoped InnerProductSpace
namespace Spectral
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (K : X → H) (μ : Measure X) [IsFiniteMeasure μ] (W : C(X, ℝ))

theorem enlarge_dim (S : Submodule ℝ H) [FiniteDimensional ℝ S] {u : H}
    (hu : u ∈ Sᗮ) (hne : u ≠ 0) :
    finrank ℝ (S ⊔ span ℝ {u} : Submodule ℝ H) = finrank ℝ S + 1 := by
  have h : Disjoint S (span ℝ {u}) := disjoint_span_singleton.mpr fun hs =>
    (inner_self_eq_zero (𝕜 := ℝ)).mp ((S.mem_orthogonal _).mp hu u hs)
  have e := S.finrank_sup_add_finrank_inf_eq (span ℝ {u})
  rw [h.eq_bot,finrank_bot,add_zero,finrank_span_singleton (K := ℝ) hne] at e
  exact e

structure Head (n : ℕ) (b : ℝ) (S : Submodule ℝ H) : Prop where
  finite : FiniteDimensional ℝ S
  dim : finrank ℝ S = n
  cross : reduces K μ W S
  ge : ∀ u ∈ S, b*⟪u,u⟫_ℝ ≤ test K μ W u
  le : ∀ u ∈ Sᗮ, test K μ W u ≤ b*⟪u,u⟫_ℝ
  from_modes : S ≤ modes K μ W (fun r => b ≤ r)

theorem grow (hK : Continuous K) {n : ℕ} {b r : ℝ} {S : Submodule ℝ H}
    (head : Head K μ W n b S) (hub : ∀ v ∈ Sᗮ, test K μ W v ≤ r * ⟪v,v⟫_ℝ)
    (u : H) (hu : u ∈ Sᗮ) (hne : u ≠ 0) (he : eigenform K μ W r u) :
    Head K μ W (n+1) r (S ⊔ span ℝ {u}) := by
  letI := head.finite
  have heu : test K μ W u = r * ⟪u,u⟫_ℝ := by rw [← mixed_diag, he u]
  have hr : r ≤ b := le_of_mul_le_mul_right
    (heu.symm.trans_le (head.le u hu)) (real_inner_self_pos.mpr hne)
  refine ⟨inferInstance,(enlarge_dim S hu hne).trans (by rw [head.dim]),?_,?_,?_,?_⟩
  · intro v hv w hw
    have h₁ : w ∈ Sᗮ := orthogonal_le (le_sup_left : S ≤ S ⊔ span ℝ {u}) hw
    have h₂ : w ∈ (span ℝ {u})ᗮ := orthogonal_le (le_sup_right : span ℝ {u} ≤ S ⊔ span ℝ {u}) hw
    have hew := mem_orthogonal_singleton_iff_inner_right.mp h₂
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hv
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    rw [mixed_comm,mixed_add K μ W hK,mixed_comm K μ W w x,head.cross x hx w h₁,
      mixed_smul, mixed_comm K μ W w u,he w,hew]
    ring
  · intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hv
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    have hz := (S.mem_orthogonal _).mp hu x hx
    rw [test_expand K μ hK W, head.cross x hx u hu,heu]
    simp only [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_comm x u,hz]
    linarith only [head.ge x hx,mul_le_mul_of_nonneg_right hr
      (real_inner_self_nonneg (x := x) : 0 ≤ ⟪x,x⟫_ℝ)]
  · exact fun v hv => hub v (orthogonal_le le_sup_left hv)
  · apply sup_le
    · refine head.from_modes.trans (span_mono ?_)
      rintro z ⟨s,hs,hm⟩
      exact ⟨s,hr.trans hs,hm⟩
    · apply span_le.mpr
      rintro z hz
      rw [mem_singleton_iff.mp hz]
      exact subset_span ⟨r,le_rfl,he⟩

variable [CompleteSpace H]

theorem initial_head (hK : Continuous K) : Head K μ W 0 (level K μ W) ⊥ := by
  refine ⟨inferInstance,by simp,?_,?_,fun v _ => test_le_level K μ hK W v,bot_le⟩
  · intro u hu v _
    rw [show u = 0 from hu]
    simp [mixed]
  · intro u hu
    rw [show u = 0 from hu]
    simp [test]

theorem step_head (hK : Continuous K) {n : ℕ} {b : ℝ} {S : Submodule ℝ H}
    (head : Head K μ W n b S) (hp : 0 < rho (test K μ W) n) :
    let r := rho (test K μ W) n
    ∃ u ∈ Sᗮ, u ≠ 0 ∧ eigenform K μ W r u ∧
      Head K μ W (n+1) r (S ⊔ span ℝ {u}) ∧
      modes K μ W (fun t => r < t) ≤ S := by
  letI := head.finite
  let r := level (compress K S) μ W
  have hr := complement_positive K μ W hK S head.dim.le hp
  obtain ⟨u,hu,hn,he⟩ := next_mode K μ W hK S head.cross hr
  have hb := complement_bound K μ W hK S
  have step := grow K μ W hK head hb u hu hn he
  have e : rho (test K μ W) n = r := by
    refine le_antisymm (rho_upper ⟨hr.le,S,inferInstance,head.dim.le,hb⟩) ?_
    exact rho_lower (test_bounded K μ hK W) _ (step.dim.symm ▸ Nat.lt_succ_self n) step.ge
  dsimp only
  rw [e]
  exact ⟨u,hu,hn,he,step,all_stronger K μ W hK S head.cross r hb⟩

theorem has_head (hK : Continuous K) {n : ℕ} (hp : 0 < rho (test K μ W) n) :
    ∃ b S, Head K μ W n b S := by
  induction n with
  | zero => exact ⟨_,_,initial_head K μ W hK⟩
  | succ n ih =>
    have hn := hp.trans_le (rho_decreases (test_bounded K μ hK W) (Nat.le_succ n))
    obtain ⟨b,S,head⟩ := ih hn
    obtain ⟨_,_,_,_,step,_⟩ := step_head K μ W hK head hn
    exact ⟨_,_,step⟩

def indexed (n : ℕ) (t : ℝ) : Prop :=
  t ∈ eigenvalues K μ W ∧
  (∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ finrank ℝ S = n ∧
    modes K μ W (fun r => 1/t < r) ≤ S) ∧
  (∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ finrank ℝ S = n+1 ∧
    S ≤ modes K μ W (fun r => 1/t ≤ r))

theorem positive_indexed (hK : Continuous K) {n : ℕ} (hp : 0 < rho (test K μ W) n) :
    indexed K μ W n (1/rho (test K μ W) n) := by
  obtain ⟨b,S,head⟩ := has_head K μ W hK hp
  obtain ⟨u,_,hu,he,step,hall⟩ := step_head K μ W hK head hp
  unfold indexed
  rw [one_div_one_div]
  refine ⟨⟨by positivity,u,hu,fun v => ?_⟩,⟨S,head.finite,head.dim,hall⟩,
    ⟨_,step.finite,step.dim,step.from_modes⟩⟩
  rw [he v]
  field_simp

end Spectral
