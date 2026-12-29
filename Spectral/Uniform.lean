import Spectral.Principal
import Spectral.Rows

/-! Exact comparison with the constant density, using positivity and
the row sum instead of differentiability of the Hilbert vectors. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Circle

theorem uniform_level {a : ℝ} (ha : 0 < a) :
    level (kernel a) volume 1 = 1/a^2 := by
  have hc := continuous_kernel ha
  let r := level (kernel a) volume 1
  have hl : 1/a^2 ≤ r := by
    have h := test_le_level _ volume hc 1 (center a)
    rw [center_energy ha] at h
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    simpa [test,center_value ha] using h
  apply le_antisymm _ hl
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hl
  obtain ⟨u,_,hu,he⟩ := top_equation _ volume hc 1 hp
  let F (x : Point) := ⟪u,kernel a x⟫_ℝ
  have hf : Continuous F := continuous_const.inner hc
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hf.pow 2).continuousOn
  have h₁ : r = ∫ y : Point, F y ^ 2 := by simpa [test,F] using hu.symm
  have hx : 0 < F x ^ 2 := by
    have e := integral_mono (point_integrable (hf.pow 2)) (integrable_const (F x ^ 2))
      (fun y => hm (mem_univ y))
    rw [h₁] at hp
    exact hp.trans_le (by simpa using e)
  have hi := he (kernel a x)
  unfold mixed at hi
  simp only [ContinuousMap.one_apply,one_mul,kernel_inner ha] at hi
  change (∫ y : Point, F y * green a |x.val-y.val|) = r*F x at hi
  apply le_of_mul_le_mul_right _ hx
  change r * F x ^ 2 ≤ _
  calc
    _ = (∫ y : Point, F x * (F y * green a |x.val-y.val|)) := by
      rw [integral_const_mul,hi]
      ring
    _ ≤ ∫ y : Point, (F x)^2 * green a |x.val-y.val| := by
      have hg : Continuous (fun y : Point => green a |x.val-y.val|) := by unfold green; fun_prop
      apply integral_mono (point_integrable (continuous_const.mul (hf.mul hg)))
        (point_integrable (continuous_const.mul hg))
      intro y
      have hy : F y ^ 2 ≤ F x ^ 2 := hm (mem_univ y)
      have e : F x * F y ≤ F x ^ 2 := by nlinarith [sq_nonneg (F x-F y)]
      change F x * (F y * green a |x.val-y.val|) ≤ F x ^ 2 * green a |x.val-y.val|
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right e
        ((green_min ha 0).1.le.trans (green_min ha _).2)
    _ = _ := by rw [integral_const_mul,green_average ha,mul_comm]

theorem uniform_bound {a P : ℝ} (ha : 0 < a) (hp : 0 ≤ P)
    (W : C(Point, ℝ)) (h : ∀ x, W x ≤ P) :
    level (kernel a) volume W ≤ P/a^2 := by
  have hc := continuous_kernel ha
  obtain ⟨u,hu,he⟩ := level_attained _ volume hc W
  have h₁ := test_le_level _ volume hc 1 u
  rw [uniform_level ha,real_inner_self_eq_norm_sq] at h₁
  have h₂ : test (kernel a) volume 1 u ≤ 1/a^2 :=
    h₁.trans (mul_le_of_le_one_right (by positivity) (by nlinarith [norm_nonneg u]))
  let f (x : Point) := ⟪u,kernel a x⟫_ℝ^2
  have hf : Continuous f := (continuous_const.inner hc).pow 2
  rw [← he]
  calc
    _ ≤ ∫ x : Point, P * f x :=
      integral_mono (point_integrable (W.continuous.mul hf))
        (point_integrable (continuous_const.mul hf))
        (fun x => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
    _ = P * test (kernel a) volume 1 u := by simp [test,integral_const_mul,f]
    _ ≤ P * (1/a^2) := mul_le_mul_of_nonneg_left h₂ hp
    _ = _ := by ring

end Spectral.Circle
