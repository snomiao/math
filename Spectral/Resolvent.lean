import Spectral.FirstOrder

/-! Pointwise kernel of the periodic Green inverse. The common jump
of the first-order kernels cancels in their difference. -/
noncomputable section
open Set MeasureTheory Real
namespace Spectral.Circle

def part (c : ℝ) (f : ℝ → ℝ) (x y : ℝ) :=
  exp (-(c*x)) * ((Iic x).indicator (fun z => exp (c*z)*f z) y +
    (exp (c*y)*f y) / (exp c - 1))

theorem part_integrable (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    IntegrableOn (part c f x) (Icc (0 : ℝ) 1) := by
  have hi : IntegrableOn (fun z => exp (c*z)*f z) (Icc (0 : ℝ) 1) :=
    (show Continuous (fun z => exp (c*z)*f z) by fun_prop).integrableOn_Icc
  exact Integrable.const_mul ((Integrable.indicator hi measurableSet_Iic).add
    (Integrable.div_const hi _)) _

theorem part_integral (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : Point) :
    (∫ y in Icc (0:ℝ) 1, part c f x y) = solve c f x := by
  have hi : IntegrableOn (fun z => exp (c*z)*f z) (Icc (0 : ℝ) 1) :=
    (show Continuous (fun z => exp (c*z)*f z) by fun_prop).integrableOn_Icc
  have hs : Icc (0:ℝ) 1 ∩ Iic x.val = Icc 0 x.val := by
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans x.property.2⟩,h.2⟩⟩
  unfold part solve accum
  rw [integral_const_mul, integral_add (Integrable.indicator hi measurableSet_Iic)
    (Integrable.div_const hi _), setIntegral_indicator measurableSet_Iic, hs,
    integral_div, intervalIntegral.integral_of_le x.property.1,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]

theorem part_sub {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (x y : ℝ) :
    (part a f x y - part (-a) f x y) / (2*a) = green a |x-y| * f y := by
  have hn : exp a - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using ha.ne')
  have hm : 1 - exp a ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr ha).ne
  have hn' : (exp a)⁻¹ - 1 ≠ 0 := by
    rw [← exp_neg]
    exact sub_ne_zero.mpr (by simpa using ha.ne')
  unfold part
  by_cases h : y ≤ x
  · have e : y ∈ Iic x := h
    rw [abs_of_nonneg (sub_nonneg.mpr h),green_as_exp ha,
      indicator_of_mem e,indicator_of_mem e]
    simp only [neg_mul,neg_neg,exp_neg]
    field_simp
    ring
  · have e : y ∉ Iic x := h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),green_as_exp ha,
      indicator_of_notMem e,indicator_of_notMem e]
    simp only [neg_mul,neg_neg,exp_neg]
    field_simp
    ring

theorem response_green {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (x : Point) :
    response a f x = ∫ y : Point, green a |x.val-y.val| * f y := by
  rw [response,← part_integral a hf,← part_integral (-a) hf,
    ← integral_sub (part_integrable a hf _) (part_integrable (-a) hf _),← integral_div]
  have e := unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc) (fun y => green a |x.val-y| * f y)
  simp_rw [part_sub ha]
  exact e.symm

end Spectral.Circle
