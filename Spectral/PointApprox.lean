import Spectral.Bumps
import Spectral.Mixture

/-! A smooth probability density approximating a point evaluation
uniformly on the energy unit ball. The target vector may be zero. -/
noncomputable section
open Real Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.Circle

theorem square_error (u v w : Space) :
    |⟪u,v⟫_ℝ^2 - ⟪u,w⟫_ℝ^2| ≤ (‖v-w‖*‖v+w‖)*⟪u,u⟫_ℝ := by
  rw [sq_sub_sq,← inner_add_right,← inner_sub_right,abs_mul,real_inner_self_eq_norm_sq]
  exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem local_test {K : Point → Space} (hc : Continuous K) {x : Point} {r B b ε : ℝ}
    {W : Density} (hs : Spike x r B W) (e : Space)
    (h : ∀ y, dist y x < r → ‖b • K y - e‖ * ‖b • K y + e‖ ≤ ε) (u : Space) :
    |b^2*test K volume W u - ⟪u,e⟫_ℝ^2| ≤ ε*⟪u,u⟫_ℝ := by
  let f := fun y => W y * (⟪u,b • K y⟫_ℝ^2-⟪u,e⟫_ℝ^2)
  have hi : Integrable f volume := point_integrable (by unfold f; fun_prop)
  have he : ∫ y, f y = b^2*test K volume W u - ⟪u,e⟫_ℝ^2 := by
    unfold f test
    simp only [real_inner_smul_right,mul_pow,mul_sub,mul_left_comm (W _) (b^2)]
    rw [integral_sub (point_integrable (by fun_prop)) (point_integrable (by fun_prop)),
      integral_const_mul,integral_mul_const]
    change _ - mass W * _ = _
    rw [hs.unit,one_mul]
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, W y * (ε*⟪u,u⟫_ℝ) := by
      apply integral_mono hi.abs (point_integrable (W.continuous.mul continuous_const))
      intro y
      dsimp only [f]
      rw [abs_mul,abs_of_nonneg (hs.nonneg y)]
      by_cases hy : dist y x < r
      · exact mul_le_mul_of_nonneg_left ((square_error u _ _).trans
          (mul_le_mul_of_nonneg_right (h y hy) real_inner_self_nonneg)) (hs.nonneg y)
      · simp [hs.zero y (le_of_not_gt hy)]
    _ = _ := by
      rw [integral_mul_const]
      change mass W * _ = _
      rw [hs.unit,one_mul]

theorem packet {K : Point → Space} (hc : Continuous K) {x : Point}
    (hx : 0 < x.val) (hx' : x.val < 1) {r b ε : ℝ} (hr : 0 < r) (e : Space)
    (h : ‖b • K x - e‖ * ‖b • K x + e‖ < ε) :
    ∃ W, Spike x r 1 W ∧ ∀ u : Space, |b^2*test K volume W u - ⟪u,e⟫_ℝ^2| ≤ ε*⟪u,u⟫_ℝ := by
  let F := fun y => ‖b • K y - e‖ * ‖b • K y + e‖
  have hf : Continuous F := by unfold F; fun_prop
  obtain ⟨δ,hd,hb⟩ := Metric.continuous_iff.mp hf x (ε-F x) (sub_pos.mpr h)
  obtain ⟨W,hs⟩ := spike_exists x hx hx' (lt_min hr hd) zero_lt_one
  refine ⟨W,⟨hs.regular,hs.nonneg,hs.unit,hs.peak,
    fun y hy => hs.zero y ((min_le_left _ _).trans hy)⟩,local_test hc hs e ?_⟩
  intro y hy
  have hi := hb y (hy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hi
  change F y ≤ ε
  linarith [(abs_lt.mp hi).2]

end Spectral.Circle
