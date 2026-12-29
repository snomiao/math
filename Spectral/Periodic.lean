import Spectral.Green

/-! The abstract sharp Rayleigh problem. A signed weight enters through
its Jordan masses and domination by two evaluations, which may depend
on the test vector. No compact-operator theorem is assumed. -/
noncomputable section
open scoped InnerProductSpace
namespace Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} (K : X → H)

def budget (s r : ℝ) : Prop :=
  ∃ (P N : ℝ) (F : H → ℝ), 0 < P ∧ 0 < N ∧ P - N = s ∧ P + N = r ∧
    dominant F ∧ ∀ u, ∃ x y, F u ≤ pair (K x) (K y) P N u

def radius (g D s : ℝ) := Real.sqrt (s^2 + 4*(1-g*s)/D)

variable {g d : ℝ} (diag : ∀ x, ⟪K x, K x⟫_ℝ = g)
  (cross : ∀ x y, d ≤ ⟪K x, K y⟫_ℝ)

include diag cross in
theorem variation_bound {s r : ℝ} (hg : 0 < g) (hd : 0 ≤ d)
    (hD : 0 < g^2-d^2) (hf : budget K s r) :
    |s| < r ∧ radius g (g^2-d^2) s ≤ r := by
  obtain ⟨P,N,F,hp,hn,rfl,rfl,⟨_,u,hu,eq⟩,hF⟩ := hf
  obtain ⟨x,y,xy⟩ := hF u
  have e := two_point_bound (K x) (K y) (diag x) (diag y) rfl hg hp.le hn.le u hu
    (eq.trans_le xy)
  have ds : 0 ≤ ⟪K x, K y⟫_ℝ^2 - d^2 := by
    nlinarith [cross x y]
  have bound : 1 ≤ score g d P N := by
    unfold score at *
    linarith only [e, mul_nonneg (mul_nonneg ds hp.le) hn.le]
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · unfold radius
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ hD]
    unfold score at bound
    linarith only [bound]

theorem radius_data {s g D : ℝ} (hD : 0 < D) (hs : g*s < 1) :
    |s| < radius g D s ∧ D * (radius g D s ^ 2 - s^2) = 4*(1-g*s) := by
  have hi : 0 < 4*(1-g*s)/D := by have := sub_pos.mpr hs; positivity
  have sq : radius g D s ^ 2 = s^2 + 4*(1-g*s)/D :=
    Real.sq_sqrt (by positivity)
  constructor
  · have hn : 0 ≤ radius g D s := Real.sqrt_nonneg _
    nlinarith [sq_abs s]
  · rw [sq, add_sub_cancel_left]
    field_simp

include diag cross in
theorem sharp_radius (hg : 0 < g) (hd : 0 ≤ d) (hD : 0 < g^2-d^2)
    (x y : X) (hxy : ⟪K x, K y⟫_ℝ = d) {s : ℝ} (hs : g*s < 1) :
    IsLeast {r | budget K s r} (radius g (g^2-d^2) s) := by
  have ⟨h,eq⟩ := radius_data hD hs
  rw [abs_lt] at h
  let R := radius g (g^2-d^2) s
  let P := (R+s)/2
  let N := (R-s)/2
  have hp : 0 < P := by unfold P R; linarith [h.1]
  have hn : 0 < N := by unfold N R; linarith [h.2]
  have e : score g d P N = 1 := by
    unfold score P N R
    linarith only [eq]
  constructor
  · refine ⟨P,N,pair (K x) (K y) P N,hp,hn,?_,?_,?_,?_⟩
    · unfold P N; ring
    · change P + N = R
      unfold P N; ring
    · exact two_point_sharp _ _ (diag x) (diag y) hxy hg hp hn.le e
    · exact fun _ => ⟨x,y,le_rfl⟩
  · exact fun _ hr => (variation_bound K diag cross hg hd hD hr).2

/-- A nonzero linear term precludes a global maximum at the origin.
Applied to a constant test function plus a multiple of any direction. -/
theorem strict_cap {s A b c : ℝ} (hb : b ≠ 0)
    (h : ∀ t : ℝ, s + 2*t*b + t^2*c ≤ A) : s < A := by
  have hs : s ≤ A := by simpa using h 0
  have hd : 0 < 1 + |c| := by positivity
  have he := h (b/(1+|c|))
  field_simp at he
  by_contra! hbad
  have eq := le_antisymm hs hbad
  rw [eq] at he
  have hh : 0 < b^2 * (2*(1+|c|) + c) :=
    mul_pos (sq_pos_of_ne_zero hb) (by linarith [neg_le_abs c, abs_nonneg c])
  linarith only [hh, he]

end Spectral
