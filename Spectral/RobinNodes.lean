import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Allocation among the nodes of a least upper mode.
The off-diagonal matrix here can have arbitrary finite size. -/
noncomputable section
open Finset
namespace Spectral.RobinNodes

variable {ι : Type*} [Fintype ι]

def energy (G : ι → ι → ℝ) (x h : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j*x i*x j*(h i-h j)^2/2

def form (G : ι → ι → ℝ) (d m y : ι → ℝ) : ℝ :=
  ∑ i, ((d i+m i)*y i^2 - ∑ j, G i j*y i*y j)

/-- The scaled matrix has a positive null vector at the proposed
allocation c. Any other allocation appears as a diagonal excess. -/
theorem ground {G : ι → ι → ℝ} {d c x : ι → ℝ}
    (sym : ∀ i j, G i j=G j i)
    (eq : ∀ i, (d i+c i)*x i=∑ j,G i j*x j)
    (m h : ι → ℝ) :
    form G d m (fun i => x i*h i) =
    energy G x h + ∑ i, (m i-c i)*x i^2*h i^2 := by
  let a i j := G i j*x i*x j*h i^2
  have sw : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := sum_comm
  have lhs (i : ι) : ∑ j, a i j = (d i+c i)*x i^2*h i^2 := by
    calc
      _ = (∑ j,G i j*x j)*(x i*h i^2) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        unfold a
        ring
      _ = _ := by rw [← eq]; ring
  have he : 2*energy G x h = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) -
      2*(∑ i, ∑ j, G i j*(x i*h i)*(x j*h j)) := by
    unfold energy
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold a
    rw [sym j i]
    ring
  rw [sw] at he
  have hsum : (∑ i, (d i+m i)*(x i*h i)^2) =
      (∑ i, ∑ j, a i j) + ∑ i, (m i-c i)*x i^2*h i^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [lhs]
    ring
  unfold form
  rw [sum_sub_distrib, hsum]
  linarith only [he]

theorem energy_nonneg {G : ι → ι → ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hG : ∀ i j, 0 ≤ G i j)
    (h : ι → ℝ) : 0 ≤ energy G x h := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have := hx i
  have := hx j
  have := hG i j
  positivity

private theorem linear_zero {a b : ℝ} (ha : 0 ≤ a)
    (pos : ∀ t : ℝ, 0 ≤ a*t^2+2*t*b) : b = 0 := by
  have hp : 0 < a+1 := by linarith
  have h := pos (-b/(a+1))
  field_simp at h
  nlinarith only [h,sq_nonneg b,mul_nonneg ha (sq_nonneg b)]

theorem zero_perturbation {G : ι → ι → ℝ} {x u : ι → ℝ}
    (pos : ∀ h : ι → ℝ, 0 ≤ energy G x h + ∑ i, u i*h i^2)
    (bal : ∑ i, u i = 0) : ∀ i, u i = 0 := by
  classical
  intro k
  let g (i : ι) : ℝ := if i=k then 1 else 0
  have h0 : ∑ i, u i*g i = u k := by simp [g]
  refine linear_zero (pos g) ?_
  intro t
  let h (i : ι) := 1+t*g i
  have he : energy G x h = energy G x g*t^2 := by
    unfold energy
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    unfold h
    ring
  have hd : ∑ i, u i*h i^2 =
      (∑ i, u i)+2*t*(∑ i, u i*g i)+(∑ i, u i*g i^2)*t^2 := by
    rw [mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold h
    ring
  rw [bal,h0] at hd
  linarith only [pos h,hd,he]

/-- A nonnegative allocation supported on the saturated coordinates
and solving the node equations is the unique cheapest allocation
that makes the form nonnegative. -/
theorem optimal {G : ι → ι → ℝ} {x d c : ι → ℝ}
    (sym : ∀ i j, G i j=G j i) (hG : ∀ i j, 0 ≤ G i j)
    (hx : ∀ i, 0 < x i) (cap : ∀ i, x i ≤ 1)
    (eq : ∀ i, (d i+c i)*x i=∑ j,G i j*x j)
    (active : ∀ i, c i=0 ∨ x i=1) :
    (∀ y : ι → ℝ, 0 ≤ form G d c y) ∧
    ∀ m : ι → ℝ, (∀ i, 0 ≤ m i) → (∀ y : ι → ℝ, 0 ≤ form G d m y) →
      (∑ i,c i) ≤ ∑ i,m i ∧ ((∑ i,c i) = ∑ i,m i → m=c) := by
  constructor
  · intro y
    let h (i : ι) := y i/x i
    have hy : y = fun i => x i*h i := by
      funext i
      exact (mul_div_cancel₀ (y i) (hx i).ne').symm
    rw [hy, ground sym eq]
    simpa using energy_nonneg hx hG h
  intro m hm feasible
  let u (i : ι) := (m i-c i)*x i^2
  have hc (h : ι → ℝ) : 0 ≤ energy G x h + ∑ i, u i*h i^2 := by
    unfold u
    rw [← ground sym eq]
    apply feasible
  have lo : 0 ≤ ∑ i,u i := by
    simpa [energy] using hc (fun _ => 1)
  have hi : (∑ i,u i) ≤ (∑ i,m i)-(∑ i,c i) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    unfold u
    rcases active i with h|h
    · rw [h,sub_zero]
      apply mul_le_of_le_one_right (hm i)
      nlinarith only [hx i,cap i]
    · simp [h]
  refine ⟨by linarith only [hi,lo],fun h => ?_⟩
  have hu := zero_perturbation hc (by linarith only [hi,lo,h])
  funext i
  have h0 : (m i-c i)*x i^2 = 0 := hu i
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (hx i).ne'))

end Spectral.RobinNodes
