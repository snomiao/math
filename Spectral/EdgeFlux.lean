import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square-product obstruction to independent motion of
the two edges. The differential assertions here work with ordinary
derivatives. For atoms the jump identity uses the average of the
left and right traces. -/

noncomputable section
open Set
namespace Spectral.EdgeFlux

/-- A contribution to the derivative of L. The spectral parameter
s may be positive or negative. -/
theorem column {u v : ℝ → ℝ} {a s w x : ℝ}
    (hu : HasDerivAt u (v x) x)
    (hv : HasDerivAt v ((a^2-s*w)*u x) x) :
    HasDerivAt (fun t => (v t)^2+a^2*(u t)^2)
      (2*a^2*(2*u x*v x)-s*(2*u x*v x)*w) x := by
  convert (hv.pow 2).add ((hu.pow 2).const_mul (a^2)) using 1
  ring

theorem jump {s u m v₁ v₂ : ℝ} (hj : v₂-v₁ = -s*m*u) :
    v₂^2-v₁^2 = -s*m*(2*u*((v₂+v₁)/2)) := by
  linarith only [congrArg (fun a => a*(v₂+v₁)) hj]

theorem product_zero {H L : ℝ → ℝ} {x p w : ℝ}
    (dH : HasDerivAt H p x) (dL : HasDerivAt L (-p*w) x)
    (hl : L x = H x*w) :
    HasDerivAt (fun s => H s * L s) 0 x := by
  convert dH.mul dL using 1
  rw [hl]
  ring

theorem product_constant {H L P w : ℝ → ℝ} {a b : ℝ}
    (ode : ∀ t ∈ Icc a b, HasDerivAt H (P t) t ∧
       HasDerivAt L (-P t*w t) t ∧ L t = H t*w t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    H x ^ 2*w x = H y ^ 2*w y := by
  let f (s : ℝ) := H s * L s
  have d : ∀ s ∈ Icc a b, HasDerivAt f 0 s := by
    intro s hs
    obtain ⟨h,k,l⟩ := ode s hs
    exact product_zero h k l
  have dc : ContinuousOn f (Icc a b) :=
    fun s hs => (d s hs).continuousAt.continuousWithinAt
  have d0 : ∀ s ∈ interior (Icc a b), HasDerivWithinAt f ((fun _ => 0) s) (interior (Icc a b)) s :=
    fun s hs => (d s (interior_subset hs)).hasDerivWithinAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) dc d0
    (fun _ _ => le_rfl)
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) dc d0
    (fun _ _ => le_rfl)
  have h : f x = f y := by
    rcases le_total x y with h|h
    · exact le_antisymm (mono hx hy h) (anti hx hy h)
    · exact le_antisymm (anti hy hx h) (mono hy hx h)
  unfold f at h
  rw [(ode x hx).2.2,(ode y hy).2.2] at h
  linarith only [h]

theorem sign_forces_zero {H w : ℝ → ℝ} {I : Set ℝ} {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hp : 0 < w x) (hn : w y < 0)
    (constant : ∀ s ∈ I, ∀ t ∈ I, H s^2*w s = H t^2*w t)
    {z : ℝ} (hz : z ∈ I) (h : w z ≠ 0) : H z = 0 := by
  have he : H z^2*w z = 0 := by
    apply le_antisymm
    · rw [constant z hz y hy]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le
    · rw [constant z hz x hx]
      exact mul_nonneg (sq_nonneg _) hp.le
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right h)

/-- If a positive block and the opposite block were proportional
on the support of a weight of both signs, they could not give
opposite energy signs. -/
theorem sign_contradiction {a b r p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a*p=b*q) (hp : 0 < p*r) (hq : q*r < 0) : False := by
  have he := congrArg (fun u => u*r) h
  linarith only [he,mul_pos ha hp,mul_neg_of_pos_of_neg hb hq]

end Spectral.EdgeFlux
