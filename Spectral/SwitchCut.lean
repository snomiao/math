import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bounds on the cut coordinate at an interior critical mean.
The two polynomial sign tests substitute coordinates on the
corresponding positive quadrants. -/

noncomputable section
namespace Spectral.SwitchCut

variable {x k v j D : ℝ}

theorem test_left (hx : 14/25 ≤ x) (hk : 0 < k) (hu : k ≤ 7/5) :
    1/(1+k*x)+x/(k+x) < 2*x/k*(1+2*x^2/9) := by
  obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨h,hh,he⟩ : ∃ h : ℝ, 0 ≤ h ∧ k = 7/(5*(1+h)) := by
    refine ⟨7/(5*k)-1, ?_, ?_⟩
    · rw [sub_nonneg,le_div_iff₀ (by positivity)]
      linarith
    · rw [add_sub_cancel]
      field_simp
  rw [he]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem test_right (hx : 14/25 ≤ x) (hk : 7/5 ≤ k) :
    (1+k*x)/((k+x)^2-(1-x^2))+x/(k+x) < 2*x/k*(1+2*x^2/9) := by
  have hd : 0 < (k+x)^2-(1-x^2) := by nlinarith [sq_nonneg x]
  have hp : 0 < k := by linarith
  have hx' : 0 < x := by linarith
  field_simp
  obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨h,hh,rfl⟩ := exists_nonneg_add_of_le hk
  rw [← sub_pos]
  ring_nf
  positivity

theorem scale_bound (hx : 0 ≤ x)
    (hk : 1 ≤ k) (hj : 0 ≤ j) (hr : j ≤ 1)
    (hl : k^2 ≤ (1+j)*(1+(1-x^2)*(1+x)/3)) :
    2/9 ≤ (1+j)/(3*k^2) ∧ k ≤ 7/4 ∧ (14/25 ≤ x → k ≤ 5/3) := by
  have h : (1-x^2)*(1+x) ≤ 3/2 := by
    nlinarith [sq_nonneg (x-1/2),show 0 ≤ x^3 by positivity]
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+j by positivity)
  have hp : 0 < k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith only [hl,h₁]
  · nlinarith only [hl,hr,h₁]
  intro hx'
  have h₂ : (1-x^2)*(1+x) ≤ 7/6 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx')
       (by nlinarith : 0 ≤ x^2+(39:ℝ)/25*x+546/625-1)]
  nlinarith only [hl,hr,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+j by positivity)]

theorem test_far (hx : 14/25 ≤ x) (hu : x < 1)
    (hk : 1 ≤ k) (hr : k ≤ 5/3) :
    1/(1+k*x)+x/(k+x) < 2*(1+k*x)/(k+x)^2 := by
  have hp : 0 < k := by linarith
  have ht : 0 < x := by linarith
  have hf : 0 < 2-k^2+k*x := by
    nlinarith [mul_le_mul_of_nonneg_right hx hp.le]
  field_simp
  linarith only [mul_pos (by nlinarith : 0 < 1-x^2) hf]

theorem cut_bound (hx : 0 < x) (hu : x < 1)
    (hk : 1 ≤ k) (hj : 0 ≤ j) (hr : j ≤ 1)
    (hl : k^2 ≤ (1+j)*(1+(1-x^2)*(1+x)/3))
    (he : D = (k+x)^2-(1-x^2)*j) (hd : (1+k*x)^2 ≤ D)
    (hv : 0 ≤ v) (hm : v*(k+x) ≤ x)
    (hb : 2*x/k*(1-v)*(1+(1-x^2)*v/x^2)*(1+(1+j)*x^2/(3*k^2))
      ≤ (1+k*x)/D+x/(k+x)) : x < 14/25 := by
  by_contra! h
  obtain ⟨h₀,_,h₁⟩ := scale_bound hx.le hk hj hr hl
  have hk' : 0 < k := by linarith
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  have ha : (1+k*x)/D ≤ 1/(1+k*x) := by
    field_simp
    linarith only [hd]
  have hl' : (1+k*x)/D+x/(k+x) < 2*x/k*(1+2*x^2/9) := by
    rcases le_total k (7/5) with hl | hl
    · exact (add_le_add_right ha _).trans_lt (test_left h hk' hl)
    · have he' : (k+x)^2-(1-x^2) ≤ D := by
        linarith only [he,mul_nonneg (sub_nonneg.mpr hr) (by nlinarith : 0 ≤ 1-x^2)]
      exact (add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ 1+k*x by positivity)
        (show 0 < (k+x)^2-(1-x^2) by nlinarith only [hx,hk,h, sq_nonneg x]) he') _).trans_lt (test_right h hl)
  have hf : 0 < 1-v := by nlinarith
  have hz : 0 < 1-x^2 := by nlinarith
  have h₃ : 1+2*x^2/9 ≤ 1+(1+j)*x^2/(3*k^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg x),
      show (1+j)*x^2/(3*k^2) = (1+j)/(3*k^2)*x^2 by ring]
  have hg : (1-v)*(1+(1-x^2)*v/x^2) < 1 := by
    by_contra! hg
    have hh := mul_le_mul hg h₃ (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*x/k by positivity),hb,hl']
  have h₂ : 2*(1+k*x)/(k+x)^2 ≤ 2*x/k*(1-v)*(1+(1-x^2)*v/x^2) := by
    field_simp at hg ⊢
    have h₄ : 0 < x^2-(1-x^2)*(1-v) := by
      by_contra! hn
      linarith only [hg,mul_nonpos_of_nonneg_of_nonpos hv hn]
    have h₅ : 0 < (k+x)*(x^2-(1-x^2)*(1-v))+(1-x^2)*x := by positivity
    linarith only [mul_nonneg (sub_nonneg.mpr hm) h₅.le]
  have h₄ := (add_le_add_right ha _).trans_lt (test_far h hu hk (h₁ h))
  linarith only [hb,h₂,h₄,mul_nonneg
    (show 0 ≤ 2*x/k*(1-v)*(1+(1-x^2)*v/x^2) by positivity)
    (show 0 ≤ (1+j)*x^2/(3*k^2) by positivity)]

end Spectral.SwitchCut
