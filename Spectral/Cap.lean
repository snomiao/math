import Spectral.Density
import Spectral.Hat

/-! Equality in the constant test is incompatible with a genuine
negative patch, even at the endpoint of the feasible range. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Circle

theorem cap {a : ℝ} (ha : 0 < a) (W : Density) (hneg : ∃ y, W y < 0)
    (h : first a W) : mass W < a^2 := by
  letI := open_positive
  have hc := continuous_kernel ha
  have he := (principal_iff _ _ hc W).mp h
  have hb := (dominant_of_level _ _ hc W he).1
  have eq : test (kernel a) volume W (center a) = mass W := by
    simp [test,mass,center_value ha]
  have h₁ := hb (center a)
  rw [eq,center_energy ha] at h₁
  refine h₁.lt_of_ne fun hm => ?_
  have hd (v : Space) := equality_test (kernel a) volume hc W 1
    (fun z => by simpa using hb z) (center a) (by rw [eq,hm,center_energy ha,one_mul]) v
  let U := {x | W x < 0}
  have hu : IsOpen U := isOpen_lt W.continuous continuous_const
  obtain ⟨v,hv,hz,x,hx,hp⟩ := supported_test a U hu hneg
  let F := fun y => ⟪v,kernel a y⟫_ℝ
  have hf : Continuous F := continuous_const.inner hc
  have hi : 0 < ∫ y, (a^2 - W y) * F y := by
    have ht : Continuous (fun y => (a^2 - W y)*F y) :=
      (continuous_const.sub W.continuous).mul hf
    apply integral_pos_of_integrable_nonneg_nonzero ht (point_integrable ht) _ (x := x)
    · exact (mul_pos (sub_pos.mpr (lt_of_lt_of_le (show W x < 0 from hx)
        (sq_nonneg a))) hp).ne'
    · intro y
      change 0 ≤ (a^2-W y) * ⟪v,kernel a y⟫_ℝ
      by_cases hy : y ∈ U
      · exact mul_nonneg (sub_nonneg.mpr ((show W y < 0 from hy).le.trans (sq_nonneg a))) (hv y)
      · rw [hz y hy,mul_zero]
  have e := hd v
  rw [one_mul,real_inner_comm,center_inner ha] at e
  simp only [mixed,center_value ha,mul_one] at e
  have e₁ : (∫ y, W y*F y) = a^2*(∫ y, F y) := e
  simp_rw [sub_mul] at hi
  rw [integral_sub (point_integrable (continuous_const.mul hf))
    (point_integrable (W.continuous.mul hf)),integral_const_mul,e₁,sub_self] at hi
  exact lt_irrefl _ hi

end Spectral.Circle
