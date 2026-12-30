import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The angular correction in the antiperiodic comparison.
The cut inequality is a concavity test after the matching relation.
All parameters in this file are real and dimensionless. -/
noncomputable section
namespace Spectral.AngleFree

theorem angular_loss {I : ℝ} (hI : 0 < I) (p j : ℝ) :
    -p^2/I = j^2*I-2*j*p-(j*I-p)^2/I := by
  field_simp
  ring

theorem phase_square (v x u k b : ℝ) :
    v*x^2+v-u^2*k^2-u^2*(b+(k-b)*x)^2 =
      (v-u^2*(k-b)^2)*(x-1)^2+2*v*x-2*(u^2*k)*(b+(k-b)*x) := by
  ring

/-- Convexity of the positive part of the angular loss in the cut test.
Here a = (1+P)^2 and c = 1-z. -/
theorem loss_mono {a c h j : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) (hp : 0 < a)
    (hh : 0 ≤ h) (hj : h ≤ j) :
    (a+h-c)^2/(a+h) ≤ (a+j-c)^2/(a+j) := by
  have hj' := hh.trans hj
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have q : c^2 ≤ (a+h)*(a+j) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hc (by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr q)]

def cut (g p z h : ℝ) :=
  let d := (1+p)^2+h
  p*((g*(1+g)-p*(g+z))*d - g*(1+g)*(1+p)*(1-z)) -
    (g+z)*h*((d-1+z)^2/d)

theorem cut_secant {g p z h j : ℝ} (hg : 0 < g) (hp : 0 < p)
    (hz : 0 ≤ z) (hl : z < 1) (hh : 0 ≤ h) (hj : h ≤ j) :
    (j-h)*cut g p z 0+h*cut g p z j ≤ j*cut g p z h := by
  have ha : 1-z ≤ (1+p)^2 := by nlinarith
  have h₁ := loss_mono (by linarith : 0 ≤ 1-z) ha (by positivity) hh hj
  rw [show (1+p)^2+h-(1-z) = (1+p)^2+h-1+z by ring,
      show (1+p)^2+j-(1-z) = (1+p)^2+j-1+z by ring] at h₁
  have hj' := hh.trans hj
  have m := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (g+z)*h*j)
  unfold cut
  dsimp only
  linarith only [m]

theorem cut_zero {g p z : ℝ} (hp : 0 < p) (hg : p < g) (hz : 0 ≤ z) :
    0 < cut g p z 0 := by
  have hg' := hp.trans hg
  have h : 0 < p*(g-p)*(1+p)*(p*g+p*z+g*z+z) := by
    have := sub_pos.mpr hg
    positivity
  simp only [cut, mul_zero, zero_mul, add_zero, sub_zero]
  linarith only [h]

/-- Positive endpoint at vanishing density. -/
theorem cut_end {g p z j : ℝ} (hp : 0 < p) (hg : p < g)
    (hz : 0 ≤ z) (hl : z < 1) (hj : 0 ≤ j)
    (he : j = (1-p/g)*(p*g-z)) : 0 < cut g p z j := by
  let d := (1+p)^2+j
  have hd : 0 < d := by dsimp [d]; positivity
  have hg' := hp.trans hg
  have hh := sub_pos.mpr hg
  have hq := sub_pos.mpr hl
  have id : d^2*g^4 * cut g p z j =
      p^2*(g-p)*(g+z)^3*(g^2+2*g+z)*(p*(g^2+2*g+z)+g*(1-z)) := by
    unfold cut
    dsimp only [d]
    have hv : (1+p)^2+j ≠ 0 := ne_of_gt hd
    field_simp
    rw [he]
    field_simp
    ring
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ d^2*g^4)
  rw [id]
  positivity

theorem cut_positive {g p z h : ℝ} (hp : 0 < p) (hg : p < g)
    (hz : 0 ≤ z) (hl : z < 1) (hh : 0 ≤ h)
    (he : h < (1-p/g)*(p*g-z)) : 0 < cut g p z h := by
  let j := (1-p/g)*(p*g-z)
  have hj : 0 < j := hh.trans_lt he
  have h₀ := cut_zero hp hg hz
  have h₁ := cut_end hp hg hz hl hj.le rfl
  have h₂ := cut_secant (hp.trans hg) hp hz hl hh he.le
  have h₃ := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr he) h₀) (mul_nonneg hh h₁.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le h₃ h₂) hj.le

theorem at_cut {g p z h T : ℝ} (hp : 0 < p) (hg : p < g)
    (hz : 0 ≤ z) (hl : z < 1) (hh : 0 ≤ h)
    (he : h < (1-p/g)*(p*g-z))
    (match_eq : T*(1+g)*(1-(1-z)*(1+p)/((1+p)^2+h)) = g+z) :
    T*h*(1-(1-z)/((1+p)^2+h))^2 < p*g*(1-T*p/g) := by
  have cc := cut_positive hp hg hz hl hh he
  have hg' := hp.trans hg
  have ph : 0 < (1+p)^2+h := by positivity
  let d := (1+p)^2+h
  let w := (1+g)*(d-(1-z)*(1+p))
  have hw : 0 < w := by
    unfold w d
    have : 0 < (1+p)^2+h-(1-z)*(1+p) := by nlinarith
    positivity
  have heq : w*T = (g+z)*d := by
    unfold w d
    field_simp at match_eq
    linarith only [match_eq]
  have id : w*(p*g*(1-T*p/g)-T*h*(1-(1-z)/d)^2) = cut g p z h := by
    rw [show w*(p*g*(1-T*p/g)-T*h*(1-(1-z)/d)^2)
          = p*g*w-(w*T)*p^2-(w*T)*h*(1-(1-z)/d)^2 by field_simp,
        heq]
    unfold cut w d
    dsimp only
    field_simp
    ring
  rw [← id] at cc
  exact sub_pos.mp (pos_of_mul_pos_right cc hw.le)

/-- For the free transfer compare the two squares after clearing the
common positive factor. At an interior point both vectors are the same
convex combination of their respective endpoint data. -/
theorem segment {a b c p q r t : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (h₁ : a^2+b^2 < c^2) (h₂ : p^2+q^2 < r^2)
    (ht : 0 ≤ t) (he : t ≤ 1) :
    ((1-t)*a+t*p)^2+((1-t)*b+t*q)^2 < ((1-t)*c+t*r)^2 := by
  have h₃ : a*p+b*q < c*r := by
    have h₄ : (a^2+b^2)*(p^2+q^2) < c^2*r^2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁.le (by positivity))
        (mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos hc))
    by_contra! hn
    linarith only [h₄,sq_nonneg (a*q-b*p),
      mul_nonneg (sub_nonneg.mpr hn) (add_nonneg ((mul_pos hc hr).le.trans hn) (mul_pos hc hr).le)]
  rcases ht.eq_or_lt with h|h
  · rw [← h]
    simpa using h₁
  have hw := sub_nonneg.mpr he
  linarith only [mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos h),
    mul_le_mul_of_nonneg_left h₁.le (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left h₃.le (mul_nonneg hw h.le)]

end Spectral.AngleFree
