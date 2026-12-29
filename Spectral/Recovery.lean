import Spectral.Measure
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spectral

/-- The interval version of exact recovery. The size bound is imposed
on the whole path. Only its level-one members have to belong to C. -/
def Bracket (C : Set ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 < 1 ∧
    1 < f 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, f t = 1 → ∃ r ∈ C, r ≤ b + ε

theorem recover {C : Set ℝ} {b : ℝ} (lb : ∀ r ∈ C, b ≤ r) (br : Bracket C b) :
    IsGLB C b := by
  refine ⟨fun r hr => lb r hr, ?_⟩
  intro a ha
  by_contra! h
  obtain ⟨f,hf,h₀,h₁,hr⟩ := br ((a-b)/2) (by linarith)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf
    (show (1 : ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁.le⟩)
  obtain ⟨r,hc,hrb⟩ := hr t ht he
  linarith [ha hc]

/-- When the three inequalities in a subcritical bracket are strict
they remain strict under a common small uniform perturbation. -/
theorem bracket_stability {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∃ δ > 0, ∀ x y : ℝ, |x-a| < δ → |y-b| < δ → x < 1 ∧ 1 < y := by
  refine ⟨min (1-a) (b-1), lt_min (by linarith) (by linarith), ?_⟩
  intro x y hx hy
  have hx₁ := (abs_lt.mp (hx.trans_le (min_le_left _ _))).2
  have hy₁ := (abs_lt.mp (hy.trans_le (min_le_right _ _))).1
  constructor <;> linarith

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Specialization to a continuous periodic Green realization.
The dimension and the construction of the energy space are left open. -/
theorem periodic_measure [T1Space X] {a s : ℝ} (ha : 0 < a)
    (K : X → H) (hK : Continuous K) (dist : X → X → ℝ)
    (diag : ∀ x, dist x x = 0)
    (rep : ∀ x y, ⟪K x, K y⟫_ℝ = green a (dist x y))
    (x y : X) (hxy : dist x y = 1/2) (hs : green a 0 * s < 1) :
    IsLeast {r | measureBudget K s r} (radius (green a 0) (1/(4*a^2)) s) := by
  have hp := green_min ha 0
  have det := green_det ha
  rw [← det]
  apply measure_minimum K (hp.1.trans_le hp.2) hp.1.le _ hs hK _ _ x y
  · rw [rep, hxy]
  · rw [det]; positivity
  · intro i; rw [rep, diag]
  · intro i j; rw [rep]; exact (green_min ha _).2

/-- The mass lower bound is sharp in the one-sign limit once there are
admissible paths with arbitrarily small negative masses. -/
theorem plateau {s : ℝ} (C : Set ℝ) (hC : ∀ r ∈ C, |s| < r)
    (br : Bracket C s) : IsGLB C s ∧ s ∉ C := by
  have h : ∀ r ∈ C, s < r := fun r hr => (le_abs_self s).trans_lt (hC r hr)
  exact ⟨recover (fun r hr => (h r hr).le) br, fun hs => (h s hs).false⟩

/-- A fixed mean on the wrong side of the constant test leaves an empty set. -/
theorem empty_at_cap {s A : ℝ} (C : Set ℝ)
    (test : ∀ r ∈ C, ∃ b c : ℝ, b ≠ 0 ∧ ∀ t : ℝ, s + 2*t*b + t^2*c ≤ A)
    (hs : A ≤ s) : C = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro r hr
  obtain ⟨b,c,hb,h⟩ := test r hr
  exact (strict_cap hb h).not_ge hs

end Spectral
