import Spectral.Rows

/-! Positive compactly supported test profiles in the integrating-factor
model. Opposite exponential factors produce piecewise linear primitives. -/
noncomputable section
open Set MeasureTheory Real Metric
open scoped InnerProductSpace
namespace Spectral.Circle

theorem opposite_inner (a : ℝ) (x y : Point) :
    ⟪primitive (-a) x,primitive a y⟫_ℝ = min x.val y.val := by
  rw [L2.inner_def]
  have e : (fun t => ⟪primitive (-a) x t, primitive a y t⟫_ℝ) =ᵐ[volume]
      (Icc 0 (min x.val y.val)).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [(segment_mem (-a) x).coeFn_toLp, (segment_mem a y).coeFn_toLp] with t ht hu
    unfold primitive
    rw [ht,hu]
    by_cases hm : t ∈ Icc 0 (min x.val y.val)
    · have hmx := Icc_subset_Icc_right (min_le_left x.val y.val) hm
      have hmy := Icc_subset_Icc_right (min_le_right x.val y.val) hm
      simp only [segment,indicator_of_mem hm,indicator_of_mem hmx,indicator_of_mem hmy,
        RCLike.inner_apply,conj_trivial,neg_mul,exp_neg,mul_inv_cancel₀ (exp_ne_zero _)]
    · rw [indicator_of_notMem hm]
      by_cases hx : t ∈ Icc 0 x.val
      · have hy : t ∉ Icc 0 y.val :=
          fun h => hm ⟨h.1,le_min hx.2 h.2⟩
        simp [segment,indicator_of_notMem hy]
      · simp [segment,indicator_of_notMem hx]
  have hxy : 0 ≤ min x.val y.val := le_min x.property.1 y.property.1
  rw [integral_congr_ae e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxy]
  simp

theorem trunc_value (a : ℝ) (x y : Point) :
    ⟪primitive (-a) x,kernel a y⟫_ℝ =
      (exp (a*y))⁻¹ * (min x.val y.val + (exp a-1)⁻¹ * x.val) := by
  rw [kernel, real_inner_smul_right,inner_add_right,real_inner_smul_right,opposite_inner]
  have e := opposite_inner a x (⟨1,zero_le_one,le_rfl⟩ : Point)
  change ⟪primitive (-a) x,primitive a 1⟫_ℝ = min x.val 1 at e
  rw [e,min_eq_left x.property.2]

theorem supported_test (a : ℝ) (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v : Space, (∀ x, 0 ≤ ⟪v,kernel a x⟫_ℝ) ∧ (∀ x ∉ U, ⟪v,kernel a x⟫_ℝ = 0) ∧
        ∃ x ∈ U, 0 < ⟪v,kernel a x⟫_ℝ := by
  obtain ⟨l,u,hu,sub⟩ := interval_in_open U hU hne
  let t : Point := ⟨(l.val+u.val)/2, by linarith [l.property.1], by linarith [u.property.2]⟩
  have ht : 2*t.val = l.val+u.val := by change 2*((l.val+u.val)/2) = _; ring
  have hm : l.val < t.val := by linarith
  have hn : t.val < u.val := by linarith
  let v := (2 : ℝ) • primitive (-a) t - primitive (-a) l - primitive (-a) u
  have eval (x : Point) : ⟪v,kernel a x⟫_ℝ = (exp (a*x))⁻¹ *
      (2*min t.val x.val-min l.val x.val-min u.val x.val) := by
    unfold v
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,trunc_value,trunc_value,trunc_value]
    have e := congrArg (fun z => (exp (a*x))⁻¹ * ((exp a-1)⁻¹*z)) ht
    linarith only [e]
  have out (x : Point) (h : x ∉ Icc l u) : ⟪v,kernel a x⟫_ℝ = 0 := by
    rw [eval]
    by_cases h₁ : l.val ≤ x.val
    · have h₂ : u.val ≤ x.val := le_of_not_ge fun h₂ => h ⟨h₁,h₂⟩
      rw [min_eq_left (hn.le.trans h₂),min_eq_left h₁,min_eq_left h₂,ht]
      ring
    · have h₂ := le_of_not_ge h₁
      rw [min_eq_right (h₂.trans hm.le),min_eq_right h₂,min_eq_right (h₂.trans hu.le)]
      ring
  refine ⟨v,?_,fun x h => out x (mt (@sub x) h),t,sub ⟨hm.le,hn.le⟩,?_⟩
  · intro x
    by_cases h : x ∈ Icc l u
    · rw [eval]
      apply mul_nonneg (by positivity)
      have h₁ : l.val ≤ x.val := h.1
      have h₂ : x.val ≤ u.val := h.2
      rw [min_eq_left h₁,min_eq_right h₂]
      rcases le_total t.val x.val with he|he
      · rw [min_eq_left he]; linarith
      · rw [min_eq_right he]; linarith
    · exact (out x h).ge
  · rw [eval,min_self,min_eq_left hm.le,min_eq_right hn.le]
    exact mul_pos (by positivity) (by linarith)

end Spectral.Circle
