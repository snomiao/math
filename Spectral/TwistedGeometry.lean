import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Geometry of a stationary antiperiodic gap.
The matching and mass relations are supplied in cleared form.
Here a is the angular contribution T(1-χ²)n², j is (1+kχ)²+θ²n²
and b = z / χ². -/

noncomputable section
namespace Spectral.TwistedGeometry

variable {g k v z b a j : ℝ}

theorem factor_bound (hg : 0 < g) (hk : k < g) (hp : 0 < k)
    (hu : g < (1+g)*k^2) : 1+1/g < (1+k^2/g)^2 := by
  have h₀ : 1 < (1+g)*g := by
    apply lt_of_mul_lt_mul_right _ hg.le
    linarith only [hu,mul_pos (by positivity : 0 < 1+g)
      (sub_pos.mpr (show k^2 < g^2 by nlinarith))]
  have h₁ : 1 < 2*k^2+k^4/g := by
    field_simp
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1+g)^2 by positivity)
    have h₂ : g^2 < ((1+g)*k^2)^2 := by nlinarith
    have h₃ := mul_pos (sub_pos.mpr hu) (by positivity : 0 < g*(1+g))
    have h₄ := mul_pos (sub_pos.mpr h₀) hg
    linarith only [h₂,h₃,h₄]
  field_simp at h₁ ⊢
  linarith only [h₁]

theorem geometry (hg : 0 < g) (hk : k < g) (hp : 0 < k)
    (hv : 0 < v) (ht : v < 1) (hz : 0 < z) (hl : z < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg₂ : b < g^2)
    (hj : (1+k^2/g)^2 ≤ j)
    (hm : z+v*(2*g+b)+a < (1-v)*k^2)
    (he : g*(1-z) = (1+g)*(v*(g+b)+a*(1-z)/j)) :
    1 < k ∧ 2*v^2 < (1-v)^2 ∧ 12/7*v < 1 := by
  have hj₁ : 1 ≤ j := le_trans (by nlinarith [show 0 < k^2/g by positivity]) hj
  have hj₀ : 0 < j := by linarith
  have a₁ : 0 ≤ a*(1-z)/j := by have := sub_pos.mpr hl; positivity
  have a₂ : a*(1-z)/j ≤ a := by
    rw [div_le_iff₀ hj₀]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  have hf : g < (1+g)*k^2 := by
    linarith only [he,mul_lt_mul_of_pos_left hm (by positivity : 0 < 1+g),
      mul_le_mul_of_nonneg_left a₂ (by positivity : 0 ≤ 1+g),hz,
      mul_nonneg (mul_nonneg hv.le hg.le) (show 0 ≤ 1+g by positivity),
      mul_nonneg (mul_nonneg hv.le (sq_nonneg k)) (show 0 ≤ 1+g by positivity)]
  have hfj := (factor_bound hg hk hp hf).trans_le hj
  have a₃ : (1+g)*(a*(1-z)/j) ≤ g*a := by
    rw [← mul_div_assoc, div_le_iff₀ hj₀]
    field_simp at hfj
    linarith only [mul_nonneg ha (sub_nonneg.mpr hfj.le),
      mul_nonneg ha (mul_nonneg (by positivity : 0 ≤ 1+g) hz.le)]
  have h₁ : 1 < k := by
    by_contra! h₁
    have hh : k^2 ≤ 1 := by nlinarith
    linarith only [he,mul_lt_mul_of_pos_left hm hg,
      mul_le_mul_of_nonneg_left hh (mul_nonneg hg.le (sub_nonneg.mpr ht.le)),
      mul_pos hv (sub_pos.mpr hg₂),a₃]
  have h₂ : v*g < 1-v := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [he,mul_pos hg hz,
      mul_nonneg (by positivity : 0 ≤ 1+g) a₁,
      mul_nonneg (by positivity : 0 ≤ (1+g)*v) hb]
  have h₃ : 2*v < (1-v)*k := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hm,hz,ha,mul_nonneg hv.le hb,mul_pos hv (sub_pos.mpr hk)]
  have h₄ : 2*v^2 < (1-v)^2 := by
    linarith only [mul_lt_mul_of_pos_left h₃ hv,
      mul_lt_mul_of_pos_left h₂ (sub_pos.mpr ht),
      mul_pos (mul_pos hv (sub_pos.mpr hk)) (sub_pos.mpr ht)]
  refine ⟨h₁,h₄,?_⟩
  nlinarith [sq_nonneg (v-5/12)]

/-- The small-angle case. We clear the square root first.
Two factorizations reduce the estimate to a cubic on [0,1]. -/
theorem small_angle {w : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) (hl : z ≤ 1/5)
    (hw : 0 ≤ w) (ht : w ≤ 1) :
    let r := 1-w/3
    16*(z+k*r)^2*(7/4+w/3) < 9*(1+k*r)^2*(k^2+3*z/4) := by
  intro r
  have hr : 0 < r := by dsimp [r]; linarith
  have hr' : r ≤ 1 := by dsimp [r]; linarith
  have hp : 0 < k := by linarith
  have hr₂ : r^2 ≤ r := by nlinarith
  have kr := le_mul_of_one_le_left hr.le hk
  have fk : (z+k*r)^2*(1+3*z/4) ≤ (z+r)^2*(k^2+3*z/4) := by
    have h : 0 ≤ 8*k*r-3*k*r^2-3*r^2+(4*k+4-6*r)*z := by
      linarith only [mul_le_mul_of_nonneg_left hr₂ hp.le,hr₂,kr,hr,
        mul_nonneg (by linarith : 0 ≤ 4*k+4-6*r) hz]
    linarith only [mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hk)) h]
  have fz : (z+r)^2*(1+3*(1/5)/4) ≤ (1/5+r)^2*(1+3*z/4) := by
    have h : 0 ≤ -15*r^2+40*r+23*z+4 := by linarith
    linarith only [mul_nonneg (by linarith : 0 ≤ 1-5*z) h]
  have fc : 16*(1/5+r)^2*(7/4+w/3) < 9*(1+r)^2*(1+3*(1/5)/4) := by
    unfold r
    linarith only [hw,sq_nonneg w,mul_le_mul_of_nonneg_left ht (sq_nonneg w)]
  have fr : (1+r)^2 ≤ (1+k*r)^2 := by nlinarith only [kr,hr]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1+3*z/4)*(1+3*(1/5)/4) by positivity)
  have f₁ := mul_le_mul_of_nonneg_right fk
      (by positivity : 0 ≤ 16*(7/4+w/3)*(1+3*(1/5)/4))
  have f₂ := mul_le_mul_of_nonneg_right fz (by positivity : 0 ≤ 16*(7/4+w/3)*(k^2+3*z/4))
  have f₃ := mul_lt_mul_of_pos_right fc (by positivity : 0 < (k^2+3*z/4)*(1+3*z/4))
  have f₄ := mul_le_mul_of_nonneg_right fr
      (by positivity : 0 ≤ 9*(k^2+3*z/4)*(1+3*z/4)*(1+3*(1/5)/4))
  linarith only [f₁,f₂,f₃,f₄]

theorem mass_angle {m A w : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) (hl : z ≤ 1/5)
    (hw : 0 ≤ w) (ht : w ≤ 1) (hm : 0 < m)
    (hm₂ : k^2+3*z/4 ≤ (7/4+w/3)*m^2)
    (ha : A*(1+k*(1-w/3)) ≤ z+k*(1-w/3)) : 4*A < 3*m := by
  have h := small_angle hk hz hl hw ht
  let r := 1-w/3
  have hr : 0 < r := by unfold r; linarith
  have hp : 0 < k := by linarith
  have h₀ : 4*(z+k*r) < 3*m*(1+k*r) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4*(z+k*r)+3*m*(1+k*r) by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 7/4+w/3 by positivity)
    dsimp only at h
    unfold r
    linarith only [h,mul_le_mul_of_nonneg_left hm₂
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (sq_nonneg (1+k*(1-w/3))))]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+k*r by positivity)
  change A*(1+k*r) ≤ z+k*r at ha
  linarith only [h₀,ha]

end Spectral.TwistedGeometry
