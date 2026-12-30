import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A lower bound on the Dirichlet slope at an interior critical
mean. The inputs include the comparison with a constant coefficient
on the negative interval. -/

noncomputable section
namespace Spectral.SwitchTrace

variable {x k v j m : ℝ}

theorem slope_test (hx : 0 < x) (hu : x ≤ 14/25)
    (hk : 0 < k) (ht : k ≤ 7/4) :
    x^2*(6+k*x)*(k+x) < (1-x^2)*(3*(k+x)+k*x^2) := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 ≤ r ∧ x = 14/(25*(1+r)) := by
    refine ⟨14/(25*x)-1, ?_, ?_⟩
    · rw [sub_nonneg,le_div_iff₀ (by positivity)]
      linarith
    · rw [add_sub_cancel]
      field_simp
  obtain ⟨h,hh,hf⟩ : ∃ h : ℝ, 0 ≤ h ∧ k = 7/(4*(1+h)) := by
    refine ⟨7/(4*k)-1, ?_, ?_⟩
    · rw [sub_nonneg,le_div_iff₀ (by positivity)]
      linarith
    · rw [add_sub_cancel]
      field_simp
  rw [he,hf]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem slope_bound (hx : 0 < x) (hu : x ≤ 14/25)
    (hk : 0 < k) (ht : k ≤ 7/4) (hj : 0 < j) (hv : v*(k+x) ≤ x)
    (hm : j*x*(1-2*v)/(k+x+k*x^2/3) ≤ m-1) :
    j*(x/(k+x)-(1-x^2)/(k+x)^2) < m-1 := by
  apply lt_of_lt_of_le _ hm
  have h₁ := slope_test hx hu hk ht
  have h₂ := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ x*(k+x) by positivity)
  field_simp
  linarith only [h₁,h₂]

end Spectral.SwitchTrace
