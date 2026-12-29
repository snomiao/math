import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp two-point inequality in any real energy space.
The mass variables include the factor Λ. The normalization is spectral level one. -/
noncomputable section
open scoped InnerProductSpace
namespace Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def score (g d P N : ℝ) : ℝ := g * (P - N) + (g^2 - d^2) * P * N

def pair (x y : H) (P N : ℝ) (u : H) : ℝ :=
  P * ⟪u, x⟫_ℝ ^ 2 - N * ⟪u, y⟫_ℝ ^ 2

def dominant (F : H → ℝ) : Prop :=
  (∀ u, F u ≤ ⟪u,u⟫_ℝ) ∧ ∃ u, u ≠ 0 ∧ ⟪u,u⟫_ℝ = F u

theorem evaluation_bound (u x y : H) (N g d : ℝ)
    (hx : ⟪x,x⟫_ℝ = g) (hy : ⟪y,y⟫_ℝ = g) (hd : ⟪x,y⟫_ℝ = d)
    (hg : 0 < g) (hn : 0 ≤ N) :
    (1 + N*g) * ⟪u,x⟫_ℝ^2 ≤
    (g + N*(g^2-d^2)) * (⟪u,u⟫_ℝ + N*⟪u,y⟫_ℝ^2) := by
  have hdet : 0 ≤ g^2-d^2 := by
    have h := real_inner_mul_inner_self_le x y
    rw [hx, hy, hd] at h
    nlinarith
  set b := g + N*(g^2-d^2)
  have hb : 0 < b := by unfold b; positivity
  let v := (1 + N*g) • x - (N*d) • y
  have vu : ⟪u,v⟫_ℝ = (1 + N*g)*⟪u,x⟫_ℝ - N*d*⟪u,y⟫_ℝ := by
    simp only [v, inner_sub_right, real_inner_smul_right]
  have vy : ⟪v,y⟫_ℝ = d := by
    simp only [v, inner_sub_left, real_inner_smul_left, hd, hy]
    ring
  have vx : ⟪v,x⟫_ℝ = b := by
    simp only [v, inner_sub_left, real_inner_smul_left, real_inner_comm x y, hd, hx, b]
    ring
  have vv : ⟪v,v⟫_ℝ = (1 + N*g)*b - N*d^2 := by
    change ⟪v,(1 + N*g) • x - (N*d) • y⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, vx, vy]
    ring
  let z := b • u - ⟪u,x⟫_ℝ • v
  have h : 0 ≤ ⟪z,z⟫_ℝ + N*⟪z,y⟫_ℝ^2 :=
    add_nonneg real_inner_self_nonneg (mul_nonneg hn (sq_nonneg _))
  simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v, vu, vv, vy] at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

theorem two_point_bound (x y : H) {P N g d : ℝ}
    (hx : ⟪x,x⟫_ℝ = g) (hy : ⟪y,y⟫_ℝ = g) (hd : ⟪x,y⟫_ℝ = d)
    (hg : 0 < g) (hp : 0 ≤ P) (hn : 0 ≤ N)
    (u : H) (hu : u ≠ 0) (h : ⟪u,u⟫_ℝ ≤ pair x y P N u) :
    1 ≤ score g d P N := by
  have e : 0 < ⟪u,u⟫_ℝ + N*⟪u,y⟫_ℝ^2 :=
    add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu) (mul_nonneg hn (sq_nonneg _))
  have t : 0 < 1 + N*g := by positivity
  unfold pair at h
  have h₁ := mul_le_mul_of_nonneg_left h t.le
  have h₂ := mul_le_mul_of_nonneg_left (evaluation_bound u x y N g d hx hy hd hg hn) hp
  apply le_of_mul_le_mul_right _ e
  unfold score
  linarith only [h₁, h₂]

/-- The two evaluation vectors give an exact extremizer, including the upper
Rayleigh bound over the entire ambient space. -/
theorem two_point_sharp (x y : H) {P N g d : ℝ}
    (hx : ⟪x,x⟫_ℝ = g) (hy : ⟪y,y⟫_ℝ = g) (hd : ⟪x,y⟫_ℝ = d)
    (hg : 0 < g) (hp : 0 < P) (hn : 0 ≤ N) (hs : score g d P N = 1) :
    dominant (pair x y P N) := by
  unfold score at hs
  have ht : 0 < 1 + N*g := by positivity
  have he : P*(g + N*(g^2-d^2)) = 1 + N*g := by linarith only [hs]
  constructor
  · intro u
    have e := mul_le_mul_of_nonneg_left (evaluation_bound u x y N g d hx hy hd hg hn) hp.le
    rw [← mul_assoc P (g + _), he] at e
    apply le_of_mul_le_mul_left _ ht
    unfold pair
    linarith only [e]
  · let v := (1 + N*g) • x - (N*d) • y
    have vy : ⟪v,y⟫_ℝ = d := by
      simp only [v, inner_sub_left, real_inner_smul_left, hd, hy]
      ring
    have vx : P * ⟪v,x⟫_ℝ = 1 + N*g := by
      simp only [v, inner_sub_left, real_inner_smul_left, real_inner_comm x y, hd, hx]
      linarith only [he]
    refine ⟨v, ?_, ?_⟩
    · intro z
      rw [z, inner_zero_left, mul_zero] at vx
      exact ht.ne vx
    · unfold pair
      change ⟪v,(1 + N*g) • x - (N*d) • y⟫_ℝ = _
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, vy]
      linarith only [congrArg (fun w => w * ⟪v,x⟫_ℝ) vx]

/-- Periodic Green kernel, expressed in terms of distance on the unit circle. -/
def green (a r : ℝ) : ℝ := Real.cosh (a*(1/2-r)) / (2*a*Real.sinh (a/2))

theorem green_min {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < green a (1/2) ∧ green a (1/2) ≤ green a r := by
  have hs : 0 < Real.sinh (a/2) := Real.sinh_pos_iff.mpr (by positivity)
  unfold green
  rw [sub_self, mul_zero, Real.cosh_zero]
  exact ⟨by positivity, div_le_div_of_nonneg_right (Real.one_le_cosh _) (by positivity)⟩

theorem green_det {a : ℝ} (ha : 0 < a) :
    green a 0 ^ 2 - green a (1/2) ^ 2 = 1 / (4*a^2) := by
  have hs : 0 < Real.sinh (a/2) := Real.sinh_pos_iff.mpr (by positivity)
  unfold green
  rw [sub_self, sub_zero, mul_zero, Real.cosh_zero, show a*(1/2) = a/2 by ring]
  field_simp
  nlinarith [Real.cosh_sq' (a/2)]

end Spectral
