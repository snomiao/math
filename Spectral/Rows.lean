import Spectral.Kernel
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! Lebesgue measure on the unit interval and the exact row integral
of the periodic Green kernel. -/
noncomputable section
open Set MeasureTheory Real Metric
open scoped InnerProductSpace
namespace Spectral.Circle

theorem interval_in_open (U : Set Point) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ l u : Point, l.val < u.val ∧ Icc l u ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let l : Point := ⟨max 0 (x.val-r/2),le_max_left _ _,
    max_le zero_le_one (by linarith [x.property.2])⟩
  let u : Point := ⟨min 1 (x.val+r/2),le_min zero_le_one (by linarith [x.property.1]),
    min_le_left _ _⟩
  refine ⟨l,u,?_,?_⟩
  · apply max_lt
    · exact lt_min zero_lt_one (by linarith [x.property.1])
    · exact lt_min (by linarith [x.property.2]) (by linarith)
  · intro y hy
    apply hball
    rw [mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
    have h₁ : max 0 (x.val-r/2) ≤ y.val := hy.1
    have h₂ : y.val ≤ min 1 (x.val+r/2) := hy.2
    constructor
    · linarith [(max_le_iff.mp h₁).2]
    · linarith [(le_min_iff.mp h₂).2]

theorem open_positive : Measure.IsOpenPosMeasure (volume : Measure Point) := by
  constructor
  intro U hU ne
  obtain ⟨l,u,h,sub⟩ := interval_in_open U hU ne
  have pos : 0 < volume (Icc l u) := by
    rw [unitInterval.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
  exact (pos.trans_le (measure_mono sub)).ne'

theorem on_interval (f : ℝ → ℝ) :
    (∫ x : Point, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc) f

theorem green_primitive {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, green a x) =
      (sinh (a/2) - sinh (a*(1/2-t))) / (2*a^2*sinh (a/2)) := by
  let f : ℝ → ℝ := fun x => -sinh (a*(1/2-x)) / (2*a^2*sinh (a/2))
  have hd (x : ℝ) : HasDerivAt f (green a x) x := by
    have he := (((hasDerivAt_id' x).const_sub (1/2)).const_mul a).sinh.neg.div_const
      (2*a^2*sinh (a/2))
    have hs : 0 < sinh (a/2) := sinh_pos_iff.mpr (by positivity)
    convert he using 1
    unfold green
    field_simp
  have hi : Continuous (green a) := by unfold green; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  unfold f
  rw [sub_zero, show a*(1/2)=a/2 by ring]
  ring

theorem green_average {a : ℝ} (ha : 0 < a) (x : Point) :
    (∫ y : Point, green a |x.val-y.val|) = 1/a^2 := by
  let f : ℝ → ℝ := fun y => green a |x.val-y|
  have hc : Continuous f := by unfold f green; fun_prop
  have hl : (∫ y in (0 : ℝ)..x.val, f y) = ∫ y in (0 : ℝ)..x.val, green a y := by
    have e : (∫ y in (0 : ℝ)..x.val, f y) =
        ∫ y in (0 : ℝ)..x.val, green a (x.val-y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le x.property.1] at hy
      simp only [f,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    rw [e,intervalIntegral.integral_comp_sub_left (green a),sub_self,sub_zero]
  have hr : (∫ y in x.val..1, f y) = ∫ y in (0 : ℝ)..1-x.val, green a y := by
    have e : (∫ y in x.val..1, f y) = ∫ y in x.val..1, green a (y-x.val) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le x.property.2] at hy
      simp only [f,abs_of_nonpos (sub_nonpos.mpr hy.1),neg_sub]
    rw [e,intervalIntegral.integral_comp_sub_right (green a),sub_self]
  have hs : 0 < sinh (a/2) := sinh_pos_iff.mpr (by positivity)
  change (∫ y : Point, f y) = _
  rw [on_interval, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x.val) (hc.intervalIntegrable x.val 1), hl, hr,
    green_primitive ha, green_primitive ha,
    show a*(1/2-(1-x.val)) = -(a*(1/2-x.val)) by ring, sinh_neg]
  field_simp
  ring

theorem point_integrable {E : Type*} [NormedAddCommGroup E] {f : Point → E}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def center (a : ℝ) : Space := a^2 • (∫ x : Point, kernel a x)

theorem center_inner {a : ℝ} (ha : 0 < a) (u : Space) :
    ⟪u,center a⟫_ℝ = a^2 * ∫ x : Point, ⟪u,kernel a x⟫_ℝ := by
  rw [center, real_inner_smul_right, integral_inner (point_integrable (continuous_kernel ha))]

theorem center_value {a : ℝ} (ha : 0 < a) (x : Point) :
    ⟪center a,kernel a x⟫_ℝ = 1 := by
  rw [real_inner_comm, center_inner ha]
  simp_rw [kernel_inner ha]
  rw [green_average ha]
  field_simp

theorem center_energy {a : ℝ} (ha : 0 < a) : ⟪center a,center a⟫_ℝ = a^2 := by
  rw [center_inner ha]
  simp [center_value ha]

end Spectral.Circle
