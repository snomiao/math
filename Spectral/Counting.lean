import Spectral.Ordered

/-! From simple positive modes to an exact count of the distinct
positive eigenvalues preceding a specified one. -/
noncomputable section
open Set Module Submodule MeasureTheory
open scoped InnerProductSpace
namespace Spectral

/-- Index from zero. This definition uses only a set of real numbers. -/
def atIndex (I : Set ℝ) (n : ℕ) (t : ℝ) : Prop :=
  t ∈ I ∧ ∃ S : Finset ℝ, S.card = n ∧ ∀ r, r ∈ S ↔ r ∈ I ∧ r < t

theorem atIndex.lt {I : Set ℝ} {m n : ℕ} {s t : ℝ}
    (hs : atIndex I m s) (ht : atIndex I n t) (h : m < n) : s < t := by
  obtain ⟨_,S,hS,hs⟩ := hs
  obtain ⟨_,T,hT,ht⟩ := ht
  by_contra! hn
  have hsub : T ⊆ S := by
    intro r hr
    obtain ⟨hi,hl⟩ := (ht r).mp hr
    exact (hs r).mpr ⟨hi,hl.trans_le hn⟩
  exact h.not_ge (hT ▸ hS ▸ Finset.card_le_card hsub)

theorem atIndex.next {I : Set ℝ} {n : ℕ} {s t : ℝ} (h : atIndex I n s) (ht : t ∈ I)
    (hlt : s < t) (hno : ∀ r ∈ I, r < t → r ≤ s) : atIndex I (n+1) t := by
  classical
  obtain ⟨hs,S,hS,he⟩ := h
  have hn : s ∉ S := fun h => lt_irrefl _ ((he _).mp h).2
  refine ⟨ht,insert s S,by rw [Finset.card_insert_of_notMem hn,hS],?_⟩
  intro r
  rw [Finset.mem_insert,he]
  constructor
  · rintro (rfl|⟨hi,hl⟩)
    · exact ⟨hs,hlt⟩
    · exact ⟨hi,hl.trans hlt⟩
  · rintro ⟨hi,hl⟩
    rcases (hno _ hi hl).eq_or_lt with e|e
    · exact Or.inl e
    · exact Or.inr ⟨hi,e⟩

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : X → H) (μ : Measure X) [IsFiniteMeasure μ] (W : C(X, ℝ))

def simpleModes : Prop :=
  ∀ r : ℝ, 0 < r → ∀ u v : H, u ≠ 0 → v ≠ 0 →
    eigenform K μ W r u → eigenform K μ W r v → ⟪u,v⟫_ℝ ≠ 0

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem eigenform.weak {r : ℝ} {u : H} (hr : 0 < r) (he : eigenform K μ W r u) :
    ∀ z, ⟪u,z⟫_ℝ = (1/r)*mixed K μ W u z := by
  intro z
  rw [he z]
  field_simp

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem stronger {t b : ℝ} (ht : t ∈ eigenvalues K μ W) (hb : 0 < b) (h : t < 1/b) :
    ∃ v, v ≠ 0 ∧ v ∈ modes K μ W (fun r => b < r) ∧ ⟪v,v⟫_ℝ = t*test K μ W v := by
  obtain ⟨hp,u,hu,he⟩ := ht
  have hlt : b < 1/t := (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hb).mp h)
  refine ⟨u,hu,subset_span ⟨1/t,hlt,?_⟩,by rw [← mixed_diag,← he]⟩
  intro z
  rw [he z]
  field_simp

variable [CompleteSpace H]

theorem adjacent (hc : Continuous K) (hs : simpleModes K μ W) {n : ℕ}
    (hp : 0 < rho (test K μ W) (n+1)) :
    1/rho (test K μ W) n < 1/rho (test K μ W) (n+1) ∧
    ∀ t ∈ eigenvalues K μ W, t < 1/rho (test K μ W) (n+1) → t ≤ 1/rho (test K μ W) n := by
  have hle := rho_decreases (test_bounded K μ hc W) (Nat.le_succ n)
  have hq := hp.trans_le hle
  obtain ⟨_,S,hS⟩ := has_head K μ W hc hq
  obtain ⟨u,_,hu,eu,hu',_⟩ := step_head K μ W hc hS hq
  obtain ⟨v,hv,hv',ev,_,hall⟩ := step_head K μ W hc hu' hp
  constructor
  · apply one_div_lt_one_div_of_lt hp
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [he] at ev
    have um : u ∈ S ⊔ span ℝ {u} := mem_sup_right (mem_span_singleton_self u)
    exact hs _ hq u v hu hv' eu ev (inner_right_of_mem_orthogonal um hv)
  · intro t ht hlt
    obtain ⟨w,hw,hsw,eq⟩ := stronger K μ W ht hp hlt
    have hl := mul_le_mul_of_nonneg_left (hu'.ge w (hall hsw)) ht.1.le
    apply (le_div_iff₀ hq).mpr
    apply le_of_mul_le_mul_right _ (real_inner_self_pos.mpr hw)
    linarith only [hl,eq]

theorem exact_count (hc : Continuous K) (hs : simpleModes K μ W) {n : ℕ}
    (hp : 0 < rho (test K μ W) n) :
    atIndex (eigenvalues K μ W) n (1/rho (test K μ W) n) := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,_,hall⟩ := step_head K μ W hc (initial_head K μ W hc) hp
    refine ⟨(positive_indexed K μ W hc hp).1,∅,rfl,fun r => ?_⟩
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hr,hl⟩
    obtain ⟨v,hv,hm,_⟩ := stronger K μ W hr hp hl
    exact hv (hall hm)
  | succ n ih =>
    have hq := hp.trans_le (rho_decreases (test_bounded K μ hc W) (Nat.le_succ n))
    obtain ⟨he,hn⟩ := adjacent K μ W hc hs hp
    exact (ih hq).next (positive_indexed K μ W hc hp).1 he hn

end Spectral
