import Spectral.Simplicity
import Spectral.Counting
import Spectral.Cluster

/-! The classical index uses the exact number of strictly smaller
positive classical eigenvalues. No counting hypothesis is imposed. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

theorem classical_index {a : ℝ} (ha : 0 < a) {W : Density} {n : ℕ}
    (hp : 0 < rho (form a W) n) : atIndex (spectrum a W) n (1/rho (form a W) n) := by
  rw [spectrum_eq ha]
  apply exact_count _ _ _ (continuous_vector ha) _ hp
  intro r hr u v hu hv eu ev
  exact simple ha u v hu hv (eigenform.weak _ _ _ hr eu) (eigenform.weak _ _ _ hr ev)

def hasRatio (a : ℝ) (W : Density) (m n : ℕ) (R : ℝ) : Prop :=
  ∃ b d, atIndex (spectrum a W) m b ∧ atIndex (spectrum a W) n d ∧ d/b = R

theorem ratio_gt {a R : ℝ} {m n : ℕ} {W : Density} (hmn : m < n)
    (h : hasRatio a W m n R) : 1 < R := by
  obtain ⟨b,d,hb,hd,rfl⟩ := h
  rw [lt_div_iff₀ hb.1.1,one_mul]
  exact hb.lt hd hmn

theorem ratio_of_rho {a R : ℝ} {m n : ℕ} {W : Density} (ha : 0 < a)
    (hR : 1 < R) (hp : 0 < rho (form a W) n)
    (he : rho (form a W) m = R*rho (form a W) n) :
    hasRatio a W m n R := by
  have hq : 0 < rho (form a W) m := he.symm ▸ mul_pos (zero_lt_one.trans hR) hp
  refine ⟨_,_,classical_index ha hq,classical_index ha hp,?_⟩
  have hr : 0 < R := zero_lt_one.trans hR
  rw [he]
  field_simp

theorem rho_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (W : Density) (k : ℕ) :
    rho (form a (c • W)) k = c*rho (form a W) k := by
  have he : form a (c • W) = fun u => c*form a W u := by
    funext u
    simpa [form] using test_affine (continuous_vector ha) W W c 0 u
  rw [he]
  exact rho_scale (test_bounded _ volume (continuous_vector ha) W) hc k

end Spectral.Dirichlet
