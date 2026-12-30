import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Perturbing a matching problem about its limiting Jacobian. -/

open Filter Set Metric Function
open scoped Topology NNReal
noncomputable section

namespace Spectral.RobinBranch

section Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A preconditioned residual map. -/
def step (Y : E →L[ℝ] E) (R : E → E) (x : E) := x-Y (R x)

theorem fixed_iff {Y : E →L[ℝ] E} (hy : Injective Y) (R : E → E) (x : E) :
    IsFixedPt (step Y R) x ↔ R x = 0 := by
  change x-Y (R x) = x ↔ R x = 0
  rw [sub_eq_self]
  exact ⟨fun h => hy (h.trans (map_zero Y).symm), fun h => by rw [h,map_zero]⟩

/-- An invertible limiting Jacobian gives uniqueness throughout the
ball where the preconditioned derivative has norm less than one.
The center residual controls the size of the perturbation. -/
theorem matching [CompleteSpace E] {Y : E →L[ℝ] E} {R : E → E} {x : E} {r : ℝ} {K : ℝ≥0}
    (hy : Injective Y) (hr : 0 ≤ r) (hk : K < 1)
    (hd : ∀ z ∈ closedBall x r, DifferentiableAt ℝ (step Y R) z)
    (hm : ∀ z ∈ closedBall x r, ‖fderiv ℝ (step Y R) z‖₊ ≤ K)
    (h0 : ‖Y (R x)‖ ≤ (1-(K:ℝ))*r) :
    ∃! y, y ∈ closedBall x r ∧ R y = 0 := by
  have hl := (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le hd hm
  have hx : x ∈ closedBall x r := mem_closedBall_self hr
  have hs : MapsTo (step Y R) (closedBall x r) (closedBall x r) := by
    intro z hz
    apply mem_closedBall.mpr
    have ex : dist (step Y R x) x = ‖Y (R x)‖ := by
      rw [dist_comm,dist_eq_norm]
      simp [step]
    apply le_trans (dist_triangle _ (step Y R x) _)
    rw [ex]
    have hu := (hl.dist_le_mul z hz x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) K.coe_nonneg)
    linarith only [hu,h0]
  have hb : ContractingWith K (hs.restrict (step Y R) _ _) :=
    ⟨hk,fun z v => hl z.2 v.2⟩
  obtain ⟨y,hy',hy0,_⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hs hb hx
      (edist_ne_top _ _)
  refine ⟨y,⟨hy',(fixed_iff hy R y).mp hy0⟩,?_⟩
  rintro z ⟨hz,hz0⟩
  have e := hb.fixedPoint_unique' (x := ⟨z,hz⟩) (y := ⟨y,hy'⟩)
    (Subtype.ext ((fixed_iff hy R z).mpr hz0)) (Subtype.ext hy0)
  exact congrArg Subtype.val e

end Perturb

/-- In the radial reduction a residual parallel to a spacelike velocity
and orthogonal to it in the energy form vanishes. -/
theorem recover {ru rv u v T : ℝ} (h : 0 < v^2-T*u^2)
    (parallel : ru*v=rv*u) (orth : rv*v=T*ru*u) :
    ru=0 ∧ rv=0 := by
  have l : ru*(v^2-T*u^2)=0 := by
    linarith only [congrArg (fun a => a*v) parallel,congrArg (fun a => a*u) orth]
  have r : rv*(v^2-T*u^2)=0 := by
    linarith only [congrArg (fun a => a*(T*u)) parallel,congrArg (fun a => a*v) orth]
  exact ⟨(mul_eq_zero.mp l).resolve_right h.ne',(mul_eq_zero.mp r).resolve_right h.ne'⟩

/-- The first integral and reversal of the difference derivative
both give the full positive jump. -/
theorem passage {T u v p q m : ℝ} (ht : 0 < T)
    (jump : m*(T*v^2-u^2)=2*(v*q-u*p)) :
    (q-T*m*v)^2/T-(p-m*u)^2=q^2/T-p^2 ∧
    v*(q-T*m*v)-u*(p-m*u)=-(v*q-u*p) := by
  constructor
  · field_simp
    linarith only [congrArg (fun a => a*(m*T)) jump]
  · linarith only [jump]

/-- The derivative data from the mean and norm constraints.
Here s is R^(p-1), E is the difference of the entropy integrals.
The pairing with the varying density is m*g + b*k. -/
theorem envelope {p s E b g m k r e : ℝ} (hp : 0 < p)
    (mean : m = -r) (norm : p*k + e*E = p*s*r) :
    -(m*g+b*k)=(g-b*s)*r + b*E/p*e := by
  rw [mean]
  field_simp
  linarith only [congrArg (fun x => b*x) norm]

theorem ratio_beta {r b s : ℝ} (hr : 0 ≤ r) (hu : r < 1) (hs : 0 < s)
    (moment : (b-1)*(1-r)+b*(1+r)*s=0) :
    b=(1-r)/(1-r+(1+r)*s) ∧ b-1-b*s= -2*s/(1-r+(1+r)*s) := by
  have ht : 0 < 1-r+(1+r)*s := by have := sub_pos.mpr hu; positivity
  constructor
  · apply (eq_div_iff ht.ne').mpr
    linarith only [moment]
  · apply (eq_div_iff ht.ne').mpr
    linarith only [moment,congrArg (fun x => x*s) moment]

/-- The sign of the reciprocal curvature on a regular branch
uses the derivative of its multiplier M. -/
theorem curvature {D d A a : ℝ} (hd : 0 < D) (ha : 0 < A) (hm : 0 < d)
    (slope : a = -A/D) :
    -((d+1)*A+D*a)/(D*A)^2 = -d/(D^2*A) ∧
    -((d+1)*A+D*a)/(D*A)^2 < 0 := by
  have h : -((d+1)*A+D*a)/(D*A)^2 = -d/(D^2*A) := by
    rw [slope]
    field_simp
    ring
  exact ⟨h,h.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hm) (by positivity))⟩

end Spectral.RobinBranch
