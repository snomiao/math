import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second variation on isolated support points of a signed
Robin minimizer, and the test for negative interior atoms. -/

noncomputable section
open Module
namespace Spectral.RobinSites

/-- The two mass tests are imposed before solving the second form
equation. The projection reports the components in the negative space.
A diagonal excess then bounds the number of independent sites. -/
theorem index_bound {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (mass : (ι → ℝ) →ₗ[ℝ] ℝ × ℝ)
    (proj : V →ₗ[ℝ] Fin m → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sym : ∀ v w, B v w = B w v)
    (index : ∀ v, proj v = 0 → 0 ≤ B v v)
    (actual trial : LinearMap.ker mass →ₗ[ℝ] V)
    (A : LinearMap.ker mass → ℝ) (Δ : ι → ℝ) (pos : ∀ i, 0 < Δ i)
    (second : ∀ z, B (actual z) (actual z) ≤ A z)
    (pairing : ∀ z, B (actual z) (trial z) = A z)
    (diagonal : ∀ z, A z - B (trial z) (trial z) = ∑ i, Δ i * z.val i ^ 2) :
    Fintype.card ι ≤ m + 2 := by
  let p := proj.comp (actual - trial)
  have trivialKer : ∀ z, p z = 0 → z = 0 := by
    intro z hz
    by_contra hn
    have hne : z.val ≠ 0 := fun he => hn (Subtype.ext he)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    change z.val i ≠ 0 at hi
    have hD : 0 < ∑ i, Δ i * z.val i ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (sq_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos (pos i) (sq_pos_of_ne_zero hi)⟩
    have h := index (actual z - trial z) hz
    simp only [map_sub, LinearMap.sub_apply, sym (trial z) (actual z), pairing] at h
    linarith only [h, second z, diagonal z, hD]
  have hp : Function.Injective p := by
    intro z w h
    exact sub_eq_zero.mp (trivialKer (z-w) (by rw [map_sub,h,sub_self]))
  have h1 := LinearMap.finrank_le_finrank_of_injective hp
  have h2 := (LinearMap.range mass).finrank_le
  have h3 := mass.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at h1
  rw [finrank_pi] at h3
  rw [finrank_prod, finrank_self] at h2
  omega

theorem diagonal_identity {u v T C μ : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (ht : T ≠ 0) :
    (C-μ)/u^2 - (C/T-μ)/v^2 =
      ((T*v^2-u^2)*C/T - μ*(v^2-u^2))/(u^2*v^2) := by
  field_simp
  ring

theorem positive_site {u v T C μ : ℝ} (hu : 0 < u) (ht : 1 < T)
    (hm : 0 < μ) (hc : μ ≤ C) (hh : 0 ≤ T*v^2-u^2) :
    v ≠ 0 ∧ 0 < (C-μ)/u^2 - (C/T-μ)/v^2 := by
  have ht0 : 0 < T := by linarith
  have hv : v ≠ 0 := by
    intro e
    rw [e] at hh
    nlinarith
  refine ⟨hv, ?_⟩
  rw [diagonal_identity hu.ne' hv ht0.ne']
  refine div_pos ?_ (by positivity)
  rw [sub_pos,lt_div_iff₀ ht0]
  have g := mul_pos (mul_pos hm (sq_pos_of_pos hu)) (sub_pos.mpr ht)
  linarith only [g, mul_nonneg hh (sub_nonneg.mpr hc)]

/-- The two bridges incident to an interior negative atom.
The variable d is half the absolute Wronskian jump, J the
absolute average, and r = a h. -/
theorem same_sign {b d J r h C T H : ℝ} (hb : 0 < b) (hh : 0 < h)
    (ht : 1 < T) (hH : 0 < H) (hd : 0 ≤ d)
    (hm : d ≤ J) (hr : J+d ≤ r)
    (bridge : b*h*C = r^2 + b^2 - J^2 - d^2)
    (jump : d^2*H^2 = b^2*((H+T*h)*(H+h))) :
    (2*b/H)*h < H*C/T := by
  have ht0 : 0 < T := by linarith
  have hg := pow_le_pow_left₀ (by linarith : 0 ≤ J+d) hr 2
  have h1 : b^2+2*d^2 ≤ b*h*C := by
    linarith only [bridge, hg, mul_nonneg (sub_nonneg.mpr hm) hd]
  have h2 : 2*b^2*T*h^2 < b*h*C*H^2 := by
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg H)
    have h4 : 0 < b^2*H^2 := by positivity
    have h5 : 0 < b^2*H*h := by positivity
    have h6 : 0 < b^2*H*h*T := by positivity
    linarith only [h3,jump,h4,h5,h6]
  field_simp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ b*h)
  linarith only [h2]

/-- Counting the sign blocks and the sign reversals not charged
against the negative index. The first hypothesis is an upper
bound on the number of mutually nonadjacent eligible sites. -/
theorem count {n eligible pos plus minus reversals atoms : ℕ}
    (hn : 2 ≤ n) (rank : (eligible+1)/2 ≤ (n-1)+2)
    (select : pos ≤ eligible) (sep : plus ≤ 2*pos+3)
    (alt : minus ≤ plus+1) (switches : reversals ≤ n-1+minus)
    (bound : atoms ≤ eligible+2+2*minus+reversals) :
    plus+minus ≤ 8*n+15 ∧ atoms ≤ 15*n+27 := by
  omega

theorem common_residual {a c e z r s t : ℝ}
    (average : c+e = 2*s)
    (matching : 2*c-z*(r+s) = 2*e-z*(s+t)) :
    c^2-a^2-z*r*s = e^2-a^2-z*s*t := by
  linarith only [congrArg (fun x => x*(c-e)) average, congrArg (fun x => x*s) matching]

/-- The two endpoint averages controlling a longest gap. -/
theorem negative_at_midpoint {x y δ T S r t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < δ)
    (ht : 1 < T) (hδ : δ*(T+1) = T-1)
    (he : 0 < S) (hr : S < r) (hs : S < t)
    (left : δ*r*x = S*y) (right : δ*t*y = S*x) :
    T*(x-y)^2 < (x+y)^2 := by
  have h1 := mul_lt_mul_of_pos_right hr (mul_pos hd hx)
  have h2 := mul_lt_mul_of_pos_right hs (mul_pos hd hy)
  have h3 : δ*x < y := lt_of_mul_lt_mul_left (by linarith only [left,h1]) he.le
  have h4 : δ*y < x := lt_of_mul_lt_mul_left (by linarith only [right,h2]) he.le
  have h5 := mul_lt_mul_of_pos_right h3 hx
  have h6 := mul_lt_mul_of_pos_right h4 hy
  have h7 := mul_lt_mul_of_pos_left (add_lt_add h5 h6) (by linarith : 0 < T+1)
  linarith only [h7,congrArg (fun z => z*(x^2+y^2)) hδ]

end Spectral.RobinSites
