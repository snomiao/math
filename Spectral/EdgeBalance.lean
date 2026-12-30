import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! What the two oriented reciprocal bounds force about the
mean. The antipodal comparison at each realized fraction is
an explicit hypothesis. -/

noncomputable section
namespace Spectral.EdgeBalance

def edge (g d x : ℝ) : ℝ :=
  Real.sqrt (d^2 + (g^2-d^2)*x^2) + g*x

def coefficient (g d t : ℝ) : ℝ :=
  Real.sqrt (g^2*(1-2*t)^2+4*t*(1-t)*d^2) + (1-2*t)*g

theorem normalize (g d t : ℝ) :
    coefficient g d t = edge g d (1-2*t) := by
  unfold coefficient edge
  rw [show g^2*(1-2*t)^2+4*t*(1-t)*d^2 =
    d^2+(g^2-d^2)*(1-2*t)^2 by ring]
  ring

variable {g d : ℝ}

theorem factor_positive (hd : 0 < d) (hg : d < g) (x : ℝ) :
    0 < g*Real.sqrt (d^2+(g^2-d^2)*x^2) + (g^2-d^2)*x := by
  have hp := hd.trans hg
  have hk : 0 < g^2-d^2 := sub_pos.mpr (pow_lt_pow_left₀ hg hd.le (by decide))
  have h : 0 < d^2+(g^2-d^2)*x^2 := by positivity
  have p : 0 < d^2*(g^2+(g^2-d^2)*x^2) := by positivity
  have he : ((g^2-d^2)*x)^2 < (g*Real.sqrt (d^2+(g^2-d^2)*x^2))^2 := by
    rw [mul_pow g,Real.sq_sqrt h.le]
    linarith only [p]
  have hq : -((g^2-d^2)*x) < g*Real.sqrt (d^2+(g^2-d^2)*x^2) := by
    by_contra! e
    have hn : 0 ≤ g*Real.sqrt (d^2+(g^2-d^2)*x^2) := by positivity
    have hle := pow_le_pow_left₀ hn e 2
    rw [neg_sq] at hle
    exact he.not_ge hle
  linarith only [hq]

theorem strict_edge (hd : 0 < d) (hg : d < g) : StrictMono (edge g d) := by
  intro x y hxy
  have hk : 0 < g^2-d^2 := sub_pos.mpr (pow_lt_pow_left₀ hg hd.le (by decide))
  let R (t : ℝ) := Real.sqrt (d^2+(g^2-d^2)*t^2)
  have idR (t : ℝ) : (R t)^2 = d^2+(g^2-d^2)*t^2 := Real.sq_sqrt (by positivity)
  have h₁ := mul_pos (sub_pos.mpr hxy) (add_pos (factor_positive hd hg y)
    (factor_positive hd hg x))
  have he : 0 < (edge g d y-edge g d x)*(R y+R x) := by
    unfold edge
    unfold R at *
    linarith only [h₁,idR y,idR x]
  exact sub_pos.mp (pos_of_mul_pos_left he
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem strict_coefficient (hd : 0 < d) (hg : d < g) :
    StrictAnti (coefficient g d) := by
  intro x y hxy
  rw [normalize,normalize]
  apply strict_edge hd hg
  linarith only [hxy]

theorem force_balance {r t h : ℝ} (hd : 0 < d) (hg : d < g)
    (hr : 0 < r)
    (hp : r*coefficient g d t/2 ≤ r*coefficient g d h/2)
    (hn : r*coefficient g d (1-t)/2 ≤ r*coefficient g d (1-h)/2) :
    t = h := by
  have dec := strict_coefficient hd hg
  have a := dec.le_iff_ge.mp (le_of_mul_le_mul_left
    (show r*coefficient g d t ≤ r*coefficient g d h by linarith only [hp]) hr)
  have b := dec.le_iff_ge.mp (le_of_mul_le_mul_left
    (show r*coefficient g d (1-t) ≤ r*coefficient g d (1-h) by linarith only [hn]) hr)
  linarith only [a,b]

theorem mean_from_pair {r p n h : ℝ} (hd : 0 < d) (hg : d < g)
    (hr : 0 < r) (he : p+n = r)
    (hp : r*coefficient g d (n/r)/2 ≤ r*coefficient g d h/2)
    (hn : r*coefficient g d (p/r)/2 ≤ r*coefficient g d (1-h)/2) :
    p-n = r*(1-2*h) := by
  rw [show p/r = 1-n/r by field_simp; linarith only [he]] at hn
  have e := force_balance hd hg hr hp hn
  rw [← e]
  field_simp
  linarith only [he]

end Spectral.EdgeBalance
