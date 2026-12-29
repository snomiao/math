import Spectral.Bumps

/-! Costs for all Lebesgue exponents, including infinity. The support
of Lebesgue measure is the whole interval, so no nonzero continuous
density can have zero cost. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Spectral.Circle

def smooth (W : Density) : Prop := ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : Point, W x = F x

theorem core_regular (W : Density) (h : smoothCore W) : smooth W := by
  obtain ⟨F,_,_,_,hf,he,_⟩ := h
  exact ⟨F,hf,he⟩

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def lpCost (W : Density) : ℝ :=
  ‖ContinuousMap.toLp (E := ℝ) p (volume : Measure Point) ℝ W‖

theorem lp_pos {W : Density} (hw : changes W) : 0 < lpCost p W := by
  letI := open_positive
  obtain ⟨x,hx⟩ := hw.1
  apply norm_pos_iff.mpr
  intro h
  rw [← map_zero (ContinuousMap.toLp (E := ℝ) p (volume : Measure Point) ℝ),
    ContinuousMap.toLp_inj] at h
  rw [h] at hx
  exact lt_irrefl _ hx

theorem lp_smul (W : Density) (c : ℝ) : lpCost p (c • W) = |c| * lpCost p W := by
  unfold lpCost
  rw [map_smul,norm_smul,Real.norm_eq_abs]

theorem lp_neg (W : Density) : lpCost p (-W) = lpCost p W := by
  unfold lpCost
  rw [map_neg,norm_neg]

theorem changes_mul {W : Density} (h : changes W) {c : ℝ} (hc : 0 < c) :
    changes (c • W) := by
  obtain ⟨⟨x,hx⟩,y,hy⟩ := h
  exact ⟨⟨x,mul_pos hc hx⟩,y,mul_neg_of_pos_of_neg hc hy⟩

theorem changes_flip {W : Density} (h : changes W) : changes (-W) := by
  obtain ⟨⟨x,hx⟩,y,hy⟩ := h
  exact ⟨⟨y,neg_pos.mpr hy⟩,x,neg_neg_of_pos hx⟩

theorem smoothCore.neg {W : Density} (h : smoothCore W) : smoothCore (-W) := by
  simpa using h.smul (-1)

theorem mass_neg (W : Density) : mass (-W) = -mass W := integral_neg _

theorem variation_neg (W : Density) : variation (-W) = variation W := by
  simp [variation]

end Spectral.Circle
