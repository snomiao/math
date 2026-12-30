import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second variation test on evaluation sites for the two
opposite principal levels. The spectral calculation provides
a comparison of the two dual quadratic costs for loads
annihilating both kernels. -/

noncomputable section
namespace Spectral.EdgeIndex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Upper bounds for the second dual cost also bound the first. -/
def Compare (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : Prop :=
  ∀ (d : E →ₗ[ℝ] ℝ), d u = 0 → d v = 0 → ∀ M : ℝ,
    (∀ y, 2*d y - B y y ≤ M) → ∀ y, 2*d y - A y y ≤ M

theorem comparison (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E)
    (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (ker : ∀ x, B x v = 0) (h : Compare A B u v)
    (z : E) (hz : B z u = 0) : B z z ≤ A z z := by
  have bound (y : E) : 2*B z y - B y y ≤ B z z := by
    have hp := pos (z-y)
    simp only [map_sub, LinearMap.sub_apply, symm y z] at hp
    linarith
  have ht := h (B z) hz (ker z) (B z z) bound z
  linarith

/-- Any two-dimensional plane contains a direction on which the
second form is no larger than the first. Nontrivial coefficients
suffice even for a possibly dependent input pair. -/
theorem plane (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E)
    (symm : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (ker : ∀ x, B x v = 0) (h : Compare A B u v) (x y : E) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      B (a • x + b • y) (a • x + b • y) ≤ A (a • x + b • y) (a • x + b • y) := by
  by_cases hx : B x u = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simpa using comparison A B u v symm pos ker h x hx
  · refine ⟨-B y u, B x u, Or.inr hx, comparison A B u v symm pos ker h _ ?_⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The two positive sites in different free gaps have vanishing
mixed entries. Thus two strictly positive diagonals are impossible. -/
theorem separated_sites (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E)
    (symmA : ∀ x y, A x y = A y x) (symmB : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) (ker : ∀ x, B x v = 0) (h : Compare A B u v)
    (x y : E) (mix : A x y = B x y) (hx : A x x < B x x) : B y y ≤ A y y := by
  by_contra! hy
  obtain ⟨a,b,hab,he⟩ := plane A B u v symmB pos ker h x y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symmA y x, symmB y x, mix] at he
  rcases hab with ha | hb
  · linarith only [he, mul_lt_mul_of_pos_left hx (sq_pos_of_ne_zero ha),
      mul_le_mul_of_nonneg_left hy.le (sq_nonneg b)]
  · linarith only [he, mul_le_mul_of_nonneg_left hx.le (sq_nonneg a),
      mul_lt_mul_of_pos_left hy (sq_pos_of_ne_zero hb)]

end Spectral.EdgeIndex
