import Spectral.Density
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A core of smooth periodic densities. Being constant near both ends
with the same value guarantees smooth gluing at the seam. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
namespace Spectral.Circle

def smoothCore (W : Density) : Prop :=
  ∃ (F : ℝ → ℝ) (c δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ F ∧ (∀ x : Point, W x = F x) ∧
    ∀ x, x ≤ δ ∨ 1-δ ≤ x → F x = c

theorem core_one : smoothCore 1 :=
  ⟨fun _ => 1,1,1,zero_lt_one,contDiff_const,fun _ => rfl,fun _ _ => rfl⟩

theorem smoothCore.smul {W : Density} (hw : smoothCore W) (r : ℝ) : smoothCore (r • W) := by
  obtain ⟨F,c,δ,hd,hF,h,e⟩ := hw
  refine ⟨fun x => r*F x,r*c,δ,hd,contDiff_const.mul hF,?_,?_⟩
  · intro x
    change r*W x = _
    rw [h]
  · intro x hx
    change r * F x = _
    rw [e x hx]

theorem smoothCore.add {V W : Density} (hv : smoothCore V) (hw : smoothCore W) :
    smoothCore (V+W) := by
  obtain ⟨F,c,δ,hd,hF,h,e⟩ := hv
  obtain ⟨G,b,ε,he,hG,i,f⟩ := hw
  refine ⟨fun x => F x + G x,c+b,min δ ε,lt_min hd he,hF.add hG,?_,?_⟩
  · intro x
    change V x+W x = _
    rw [h,i]
  · intro x hx
    change F x + G x = _
    have h₁ := min_le_left δ ε
    have h₂ := min_le_right δ ε
    rw [e x (by rcases hx with h|h; exact Or.inl (h.trans h₁); exact Or.inr (by linarith)),
      f x (by rcases hx with h|h; exact Or.inl (h.trans h₂); exact Or.inr (by linarith))]

theorem smoothCore.sub {V W : Density} (hv : smoothCore V) (hw : smoothCore W) :
    smoothCore (V-W) := by
  simpa [sub_eq_add_neg] using hv.add (hw.smul (-1))

structure Spike (x : Point) (r B : ℝ) (W : Density) : Prop where
  regular : smoothCore W
  nonneg : ∀ y, 0 ≤ W y
  unit : mass W = 1
  peak : B < W x
  zero : ∀ y, r ≤ dist y x → W y = 0

theorem spike_exists (x : Point) (hx : 0 < x.val) (hx' : x.val < 1)
    {r B : ℝ} (hr : 0 < r) (hB : 0 < B) : ∃ W, Spike x r B W := by
  let d := (min (min r (1/(2*B))) (min x.val (1-x.val)))/2
  have h₁ : 0 < min (min r (1/(2*B))) (min x.val (1-x.val)) :=
    lt_min (lt_min hr (by positivity)) (lt_min hx (by linarith))
  have hd : 0 < d := half_pos h₁
  have hu : d < min (min r (1/(2*B))) (min x.val (1-x.val)) := half_lt_self h₁
  obtain ⟨⟨hdr,hdb⟩,⟨hdl,hdu⟩⟩ := (show (d < r ∧ d < 1/(2*B)) ∧
    d < x.val ∧ d < 1-x.val by simpa only [lt_min_iff] using hu)
  let f : ContDiffBump x.val := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let W : Density := ⟨fun y => f.normed volume y.val,
    f.continuous_normed.comp continuous_subtype_val⟩
  have out (y : ℝ) (hy : d ≤ dist y x.val) : f.normed volume y = 0 := by
    rw [f.normed_def,f.zero_of_le_dist hy,zero_div]
  have out' (y : ℝ) (hy : y ≤ x.val-d ∨ x.val+d ≤ y) : f.normed volume y = 0 := by
    apply out
    rw [Real.dist_eq, le_abs]
    rcases hy with h|h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine ⟨W,?_,fun y => f.nonneg_normed _,?_,?_,?_⟩
  · refine ⟨f.normed volume,0,min (x.val-d) (1-x.val-d),lt_min (by linarith) (by linarith),
      f.contDiff_normed,fun _ => rfl,?_⟩
    intro y hy
    apply out'
    rcases hy with h|h
    · exact Or.inl (h.trans (min_le_left _ _))
    · exact Or.inr (by linarith [min_le_right (x.val-d) (1-x.val-d)])
  · change (∫ y : Point, f.normed volume y.val) = 1
    rw [on_interval,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, f.integral_normed]
    intro y hy
    apply out'
    by_cases h : 0 ≤ y
    · have h' : ¬ y ≤ 1 := fun h' => hy ⟨h,h'⟩
      exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · change B < f.normed volume x.val
    rw [f.normed_def, f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)]
    apply (lt_div_iff₀ (f.integral_pos (μ := volume))).mpr
    have hm : (∫ t, f t) ≤ 2*d := by
      have hlim := f.integral_le_measure_closedBall volume
      rw [Real.volume_real_closedBall f.rOut_pos.le] at hlim
      exact hlim
    rw [lt_div_iff₀ (by positivity : 0 < 2*B)] at hdb
    nlinarith
  · exact fun y h => out _ (hdr.le.trans h)

theorem Spike.average {x : Point} {r B : ℝ} {W : Density} (h : Spike x r B W)
    (F : Point → ℝ) (hf : Continuous F) {ε : ℝ}
    (hlocal : ∀ y, dist y x < r → |F y - F x| < ε) :
    F x - ε ≤ (∫ y, W y * F y) ∧ (∫ y, W y * F y) ≤ F x + ε := by
  have hi (t : ℝ) : (∫ y, W y * t) = t := by
    rw [integral_mul_const]
    change mass W * t = _
    rw [h.unit,one_mul]
  have hj := point_integrable (W.continuous.mul hf)
  constructor
  · conv_lhs => rw [← hi (F x - ε)]
    apply integral_mono (point_integrable (W.continuous.mul continuous_const)) hj
    intro y
    by_cases hy : dist y x < r
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (hlocal y hy)).1]) (h.nonneg y)
    · simp [h.zero y (le_of_not_gt hy)]
  · conv_rhs => rw [← hi (F x + ε)]
    apply integral_mono hj (point_integrable (W.continuous.mul continuous_const))
    intro y
    by_cases hy : dist y x < r
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (hlocal y hy)).2]) (h.nonneg y)
    · simp [h.zero y (le_of_not_gt hy)]

end Spectral.Circle
