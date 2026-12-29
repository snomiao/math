import Spectral.Principal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Zero-based Courant–Fischer levels, padded with zero. The min–max
comparison and the error estimate allow arbitrary finite rank tests. -/
noncomputable section
open Set Module Submodule MeasureTheory
open scoped InnerProductSpace
namespace Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def limits (Q : H → ℝ) (n : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ S : Submodule ℝ H, FiniteDimensional ℝ S ∧ finrank ℝ S ≤ n ∧
    ∀ u ∈ Sᗮ, Q u ≤ r*⟪u,u⟫_ℝ}

def rho (Q : H → ℝ) (n : ℕ) := sInf (limits Q n)

def boundedForm (Q : H → ℝ) : Prop := ∃ b, ∀ u, Q u ≤ b*⟪u,u⟫_ℝ

theorem upper_exists {Q : H → ℝ} (h : boundedForm Q) (n : ℕ) :
    (limits Q n).Nonempty := by
  obtain ⟨b,hb⟩ := h
  exact ⟨max b 0,le_max_right _ _,⊥,inferInstance,by simp,fun u _ =>
    (hb u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) real_inner_self_nonneg)⟩

theorem rho_upper {Q : H → ℝ} {n : ℕ} {r : ℝ} (h : r ∈ limits Q n) : rho Q n ≤ r :=
  csInf_le ⟨0,fun _ hb => hb.1⟩ h

theorem rho_nonneg {Q : H → ℝ} (h : boundedForm Q) (n : ℕ) : 0 ≤ rho Q n :=
  le_csInf (upper_exists h n) fun _ he => he.1

theorem rho_decreases {Q : H → ℝ} (h : boundedForm Q) {m n : ℕ} (hm : m ≤ n) :
    rho Q n ≤ rho Q m := by
  apply le_csInf (upper_exists h m)
  rintro r ⟨hr,S,hS,hd,hb⟩
  exact rho_upper ⟨hr,S,hS,hd.trans hm,hb⟩

theorem bigger_meets (E S : Submodule ℝ H) [FiniteDimensional ℝ S]
    (h : finrank ℝ S < finrank ℝ E) :
    ∃ u : H, u ∈ E ∧ u ∈ Sᗮ ∧ u ≠ 0 := by
  by_contra! hn
  let T : E →ₗ[ℝ] S := S.orthogonalProjection.toLinearMap.comp E.subtype
  have ht : Function.Injective T := by
    intro x y e
    have he : T (x-y) = 0 := by rw [map_sub,e,sub_self]
    have hz := hn (↑(x-y) : H) (x-y).property
      (Submodule.orthogonalProjection_eq_zero_iff.mp he)
    exact sub_eq_zero.mp (Subtype.ext hz)
  exact h.not_ge (LinearMap.finrank_le_finrank_of_injective ht)

theorem rho_lower {Q : H → ℝ} (h : boundedForm Q) (E : Submodule ℝ H)
    {n : ℕ} (hd : n < finrank ℝ E) {r : ℝ}
    (hb : ∀ u ∈ E, r*⟪u,u⟫_ℝ ≤ Q u) : r ≤ rho Q n := by
  apply le_csInf (upper_exists h n)
  rintro a ⟨_,S,hS,he,hu⟩
  obtain ⟨u,h₁,h₂,h₃⟩ := bigger_meets E S (he.trans_lt hd)
  exact le_of_mul_le_mul_right ((hb u h₁).trans (hu u h₂)) (real_inner_self_pos.mpr h₃)

theorem rho_compare {Q T : H → ℝ} (ht : boundedForm T) (n : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ u, Q u ≤ T u + ε*⟪u,u⟫_ℝ) : rho Q n ≤ rho T n + ε := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (upper_exists ht n)
  rintro r ⟨hr,S,hS,hd,hb⟩
  rw [sub_le_iff_le_add]
  refine rho_upper ⟨add_nonneg hr he,S,hS,hd,fun u hu => ?_⟩
  rw [add_mul]
  exact (h u).trans (add_le_add (hb u hu) le_rfl)

theorem rho_difference {Q T : H → ℝ} (hq : boundedForm Q) (ht : boundedForm T)
    (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) (h : ∀ u, |Q u - T u| ≤ ε*⟪u,u⟫_ℝ) :
    |rho Q n - rho T n| ≤ ε := by
  have h₁ := rho_compare (Q := Q) ht n he (fun u => by linarith [(abs_le.mp (h u)).2])
  have h₂ := rho_compare (Q := T) hq n he (fun u => by linarith [(abs_le.mp (h u)).1])
  rw [abs_le]
  constructor <;> linarith

theorem rho_scale {Q : H → ℝ} (h : boundedForm Q) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    rho (fun u => c * Q u) n = c * rho Q n := by
  have hb : boundedForm (fun u => c*Q u) := by
    obtain ⟨b,hu⟩ := h
    exact ⟨c*b,fun u => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hu u) hc.le⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    apply le_csInf (upper_exists h n)
    rintro r ⟨hr,S,hS,hd,hu⟩
    rw [div_le_iff₀' hc]
    exact rho_upper ⟨mul_nonneg hc.le hr,S,hS,hd,fun u h' => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hu u h') hc.le⟩
  · apply le_csInf (upper_exists hb n)
    rintro r ⟨hr,S,hS,hd,hu⟩
    rw [← le_div_iff₀' hc]
    refine rho_upper ⟨div_nonneg hr hc.le,S,hS,hd,fun u h' => ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    exact hu u h'

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (K : X → H) (μ : Measure X) [IsFiniteMeasure μ] [CompleteSpace H]

theorem test_bounded (hK : Continuous K) (W : C(X, ℝ)) : boundedForm (test K μ W) :=
  ⟨level K μ W,test_le_level K μ hK W⟩

end Spectral
