import Spectral.Minmax
import Spectral.Mixture

/-! Continuity of every reciprocal level on the space of continuous
weights, even when fewer than the requested number are positive. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.Circle

theorem zero_level {K : Point → Space} (hc : Continuous K) :
    level K volume 0 = 0 := by
  obtain ⟨u,_,h⟩ := level_attained K volume hc 0
  simpa [test] using h.symm

theorem rho_one_side {K : Point → Space} (hc : Continuous K) (V W : Density) (k : ℕ) :
    rho (test K volume V) k - rho (test K volume W) k ≤ |level K volume (V-W)| := by
  have eq (u : Space) : test K volume (V-W) u =
      test K volume V u - test K volume W u := by
    simpa [sub_eq_add_neg] using test_affine hc V W 1 (-1) u
  rw [sub_le_iff_le_add']
  apply rho_compare (test_bounded K volume hc W) k (abs_nonneg _)
  intro u
  have h := (test_le_level K volume hc (V-W) u).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) real_inner_self_nonneg)
  rw [eq] at h
  linarith only [h]

theorem continuous_rho {K : Point → Space} (hc : Continuous K) (k : ℕ) :
    Continuous (fun W : Density => rho (test K volume W) k) := by
  refine Metric.continuous_iff.mpr fun W ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.continuous_iff.mp (level_continuous K volume hc) 0 ε he
  have bound (V Z : Density) (h : dist V Z < δ) :
      rho (test K volume V) k - rho (test K volume Z) k < ε := by
    have hl := hu (V-Z) (by rw [dist_zero_right,← dist_eq_norm]; exact h)
    rw [Real.dist_eq,zero_level hc,sub_zero] at hl
    exact (rho_one_side hc V Z k).trans_lt hl
  refine ⟨δ,hd,fun V h => ?_⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [bound W V (by rwa [dist_comm])],bound V W h⟩

theorem exists_positive {K : Point → Space} {W : Density} {k : ℕ}
    (hp : 0 < rho (test K volume W) k) : ∃ x, 0 < W x := by
  by_contra! h
  apply hp.not_ge
  refine rho_upper ⟨le_rfl,⊥,inferInstance,by simp,fun u _ => ?_⟩
  rw [zero_mul]
  exact integral_nonpos (fun x => mul_nonpos_of_nonpos_of_nonneg (h x) (sq_nonneg _))

theorem strict_mean {W : Density} (h : changes W) : |mass W| < variation W := by
  obtain ⟨x,hx⟩ := h.2
  have h₁ := mass_positive h.1
  have h₂ := mass_positive (W := -W) ⟨x,neg_pos.mpr hx⟩
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,mass_split W,variation_split W]

end Spectral.Circle
