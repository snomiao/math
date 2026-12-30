import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Direction of a stationary crossing. The spatial identities and
bounds are separate from these estimates of the parameter derivatives.
Lengths have been rescaled by the transfer parameter b. -/
noncomputable section
namespace Spectral.TwistedGap
variable {g k z v N H M A m e : ℝ}

/-- A is the negative mass times b, m is μb, e is Eb and z is b².
The last implication is the small-angle estimate in TwistedGeometry. -/
theorem incompatible (hg : 1 < g) (hz : 0 < z)
    (ha : A*(1+g) ≤ g+z) (he : m-A ≤ e) (he₂ : 2*z ≤ 3*m*e)
    (hp : 0 < e) (hm : 3*M*(1-z) > 2*(2*g+1)) (hm' : 2 < M)
    (hs : m < 1 → z < 1/5 → 4*A < 3*m) :
    A < 3*(M-1)*e := by
  have h₁ : 0 < M-1 := by linarith
  have h₂ : 0 < 1+g := by linarith
  by_cases h : 1 ≤ m
  · apply lt_of_mul_lt_mul_right _ h₂.le
    have h₃ : 1-z ≤ e*(1+g) := by
      linarith only [ha,mul_le_mul_of_nonneg_right he h₂.le,
        mul_le_mul_of_nonneg_right h h₂.le]
    linarith only [mul_le_mul_of_nonneg_left h₃ h₁.le,hm,ha,hg,hz]
  have h₀ := lt_of_not_ge h
  by_cases h₃ : z < 1/5
  · linarith only [hs h₀ h₃,he,mul_pos (sub_pos.mpr hm') hp]
  have hl : 1/5 ≤ z := le_of_not_gt h₃
  have h₄ : 10*g-1 < 6*(M-1) := by
    linarith only [hm,mul_le_mul_of_nonneg_left hl (show 0 ≤ M by linarith)]
  have h₅ : 3*g ≤ (10*g^2+9*g-4)*z := by
    have h : 0 < 10*g^2+9*g-4 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hl h.le,hg,sq_nonneg (g-1)]
  have h₆ : 2*z < 3*e := by linarith only [he₂,mul_lt_mul_of_pos_right h₀ hp]
  apply lt_of_mul_lt_mul_right _ h₂.le
  linarith only [ha,h₅,mul_lt_mul_of_pos_right h₄ (mul_pos hz h₂),
    mul_lt_mul_of_pos_right h₆ (mul_pos h₁ h₂)]

theorem lower (hg : 1 < g) (hk : 1 < k) (ht : v < 1/2)
    (hz : 0 < z) (hp : 0 < M)
    (hm : (2*g+k^2)*(1-v) < M*(1-z)*(1-v/2)) :
    3*M*(1-z) > 2*(2*g+1) ∧ 2 < M ∧ g < M-1 := by
  have h₁ : (2*g+1)*(1-v) < M*(1-z)*(1-v/2) := by
    linarith only [hm,mul_pos (show 0 < k^2-1 by nlinarith) (by linarith : 0 < 1-v)]
  have h₂ : 3*M*(1-z) > 2*(2*g+1) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-v/2 by linarith)
    linarith only [h₁,mul_pos (show 0 < 2*g+1 by linarith) (by linarith : 0 < 1-2*v)]
  exact ⟨h₂,by linarith only [h₂,hg,mul_pos hp hz],by linarith only [h₂,hg,mul_pos hp hz]⟩

theorem select (hg : 1 < g) (hk : 1 < k) (ht : v < 1/2)
    (hz : 0 < z) (html : M = max 1 (max (1+H) N))
    (hm : (2*g+k^2)*(1-v) < M*(1-z)*(1-v/2))
    (ha : A*(1+g) ≤ g+z) (he : m-A ≤ e) (he₂ : 2*z ≤ 3*m*e)
    (hp : 0 < e) (hs : m < 1 → z < 1/5 → 4*A < 3*m)
    (hu : M = N → 3*(M-1)*e ≤ A) :
    M = 1+H ∧ N < 1+H ∧ g < H := by
  have h₀ : 1 ≤ M := by rw [html]; exact le_max_left _ _
  obtain ⟨h₁,h₂,h₃⟩ := lower hg hk ht hz (show 0 < M by linarith) hm
  have h₄ := incompatible hg hz ha he he₂ hp h₁ h₂ hs
  have h₅ : M ≠ N := fun eq => h₄.not_ge (hu eq)
  have hm' : M = max (1+H) N := by
    have lt : 1 < M := by linarith
    rw [html] at lt
    have hlt : 1 < max (1+H) N := (lt_max_iff.mp lt).resolve_left (lt_irrefl _)
    exact html.trans (max_eq_right hlt.le)
  have hn : N < 1+H := lt_of_not_ge fun hn => h₅ (hm'.trans (max_eq_right hn))
  have h := hm'.trans (max_eq_left hn.le)
  exact ⟨h,hn,by linarith⟩

theorem direction {Q : ℝ} (hg : 1 < g) (hk : 1 < k)
    (ht : 2*v^2 < (1-v)^2) (hv : 0 < v)
    (hz : 0 < z) (hp : 0 < M)
    (hm : (2*g+k^2)*(1-v) < M*(1-z)*(1-v/2))
    (hq : M*(1-v)*(1-v/2) ≤ 2*Q) : 1/2 < Q := by
  have h₀ : v < 5/12 := by nlinarith [sq_nonneg (v-5/12)]
  have h₁ : 3*(1-v) < M*(1-v/2) := by
    linarith only [hm,mul_pos (show 0 < 2*g+k^2-3 by nlinarith)
      (show 0 < 1-v by linarith),mul_pos (mul_pos hp hz) (show 0 < 1-v/2 by linarith)]
  linarith only [hq,mul_lt_mul_of_pos_right h₁ (show 0 < 1-v by linarith),
    h₀,sq_nonneg (v-5/12)]

/-- After division by γ sinh²(d), the only possibly increasing summand
is G = sν²/γ. Its derivative is controlled by the decrease of J. -/
theorem cross {Q I J G I₁ J₁ G₁ : ℝ} (hg : g < H) (hn : N < 1+H)
    (hq : 1/2 < Q) (hi : 0 < I) (hj : 0 < J) (hc : 0 < G)
    (hg₁ : 2*G < g*J)
    (di : I₁ ≤ (1-2*Q)*I) (dj : J₁ < (-Q-(H-1)/2)*J)
    (dc : G₁ = (N-H)*G) : I₁+J₁+G₁ < 0 := by
  linarith only [di,dj,dc,hg₁,mul_pos (sub_pos.mpr hg) hj,
    mul_pos (sub_pos.mpr hq) hi,mul_pos (sub_pos.mpr hq) hj,
    mul_pos (sub_pos.mpr hn) hc]

end Spectral.TwistedGap
