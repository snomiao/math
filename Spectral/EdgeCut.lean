import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Flux and length estimates in the optimizer with one positive
atom. Angles use U = sqrt(F) sin(theta), V = sqrt(F) cos(theta). -/

noncomputable section
open Real
namespace Spectral.EdgeCut

def flux (u v p q : ℝ) := u*p+v*q
def angular (u v p q : ℝ) := p*v-u*q

theorem arc_constant (u v p q : ℝ) :
    flux u v p q ^ 2 = (u^2+v^2)^2 - (angular u v p q)^2 +
      (p^2+q^2-(u^2+v^2))*(u^2+v^2) := by
  unfold flux angular
  ring

theorem jump {T : ℝ} (hT : 0 < T) (u v p q m : ℝ) :
    (T*u^2-v^2-T*(p-m*u/T)^2+(q+m*v)^2) -
       (T*u^2-v^2-T*p^2+q^2) =
    m*(flux u v p q + flux u v (p-m*u/T) (q+m*v)) := by
  unfold flux
  field_simp
  ring

theorem free_end {C j n h m : ℝ} (hc : 1 < C) (hm : 1 ≤ m)
    (he : n^2 = C^2-j^2+h*C) (hk : 0 = m^2-j^2+h*m) :
    n^2 ≤ (C-1)*(C+j^2) := by
  have h1 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have h2 : h ≤ j^2-1 := by
    apply le_of_mul_le_mul_left _ h1
    linarith only [hk, mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg j),
      mul_nonneg (sub_nonneg.mpr hm) h1.le]
  linarith only [he, mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ C)]

theorem hit_end {C j n h b : ℝ} (hc : 1 < C)
    (he : n^2 = C^2-j^2+h*C) (hk : b^2 = 1-j^2+h) :
    (C-1)*(C+j^2) ≤ n^2 := by
  have h1 : j^2 - 1 ≤ h := by linarith only [hk, sq_nonneg b]
  linarith only [he, mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ C)]

/-- At the end with nonpositive incoming angular quantity, the
opposite incoming value has strictly bigger square. -/
theorem incoming {j k : ℝ} (hj : j ≤ 0) (hk : 0 < j + k) : j^2 < k^2 := by
  have h : 0 < k-j := by linarith
  linarith only [mul_pos hk h]

/-- The indices are oriented ends at the positive atoms. A member
of s faces a gap with no negative support. At the other end of that
gap the incoming sign is reversed. The successor uses that end. -/
theorem no_empty {ι : Type*} (s : Finset ι) (b j : ι → ℝ)
    {C : ℝ} (hc : 1 < C)
    (free : ∀ i ∈ s, b i ^ 2 ≤ (C-1)*(C+j i ^ 2))
    (hits : ∀ i, i ∉ s → (C-1)*(C+j i ^ 2) ≤ b i ^ 2)
    (next : ∀ i ∈ s, ∃ k, b i = b k ∧ j i ^ 2 < j k ^ 2) :
    s = ∅ := by
  classical
  by_contra hn
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => j i ^ 2)
    (Finset.nonempty_iff_ne_empty.mpr hn)
  obtain ⟨k,hb,hk⟩ := next i hi
  have hne : k ∉ s := fun hx => hk.not_ge (hm k hx)
  have hh := hits k hne
  rw [← hb] at hh
  exact (mul_lt_mul_of_pos_left (add_lt_add_left hk C) (sub_pos.mpr hc)).not_ge
    (hh.trans (free i hi))

theorem density {u r d : ℝ} (hu : u^2 < 1)
    (h : (u^2-1)*d = 1+(u^2-r^2)/(1-u^2)) :
    d = -(1-r^2)/(1-u^2)^2 := by
  have hi : 0 < 1-u^2 := by linarith
  field_simp at h ⊢
  linarith

/-- The two-site transition written directly as a mass balance,
with t = tanh L and s = sinh² L. -/
theorem switch {C s t : ℝ} (hc : 1 < C) (hs : 0 ≤ s)
    (ht : t^2 = s/(1+s)) :
    1+(1+C)*s ≤ C ↔ 2*t^2 ≤ 1-1/C := by
  have hp : 0 < C := by linarith
  rw [ht]
  field_simp
  constructor <;> intro h <;> linarith

/-- The two scalar powers in the angular derivative have positive
product. Here x = sin²(theta) and b = c - (c-x)h. -/
theorem length_factor {c x b h : ℝ} (h1 : 0 < b) (h2 : b ≤ x)
    (h3 : x < c) (h4 : c < 1) (hh : 1 ≤ h) (e : b = c-(c-x)*h) :
    1 < Real.sqrt (x*(1-x)*h/(b*(1-b))) * (c/b+(1-c)/(1-b)) := by
  have hc : b < c := h2.trans_lt h3
  have hb : 0 < 1-b := by linarith
  have hh' : 1-b ≤ (1-x)*h := by
    linarith only [e, mul_nonneg (sub_nonneg.mpr h4.le) (sub_nonneg.mpr hh)]
  have h5 : 1 ≤ x*(1-x)*h/(b*(1-b)) := by
    rw [le_div_iff₀ (mul_pos h1 hb)]
    linarith only [mul_le_mul_of_nonneg_left hh' h1.le,
      mul_le_mul_of_nonneg_right h2 (hb.le.trans hh')]
  have h6 := Real.sqrt_le_sqrt h5
  rw [Real.sqrt_one] at h6
  have h7 : 1 < c/b+(1-c)/(1-b) := by
    have ha := (one_lt_div h1).mpr hc
    have ha' := div_pos (sub_pos.mpr h4) hb
    linarith
  exact h7.trans_le (le_mul_of_one_le_left (by linarith) h6)

theorem height_factor {c b : ℝ} (hc : 0 < c) (hd : c < 1)
    (hb : 0 < b) (he : b < c) :
    0 < 1+(c-b)*(1-2*b)/(b*(1-b)) := by
  have hp : 0 < 1-b := by linarith
  field_simp
  linarith only [sq_nonneg (b-c), mul_pos hc (sub_pos.mpr hd)]

end Spectral.EdgeCut
