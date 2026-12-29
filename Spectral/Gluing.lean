import Spectral.Bumps

/-! Periodization of the smooth recovery core as functions on the line. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spectral.Circle

def smoothPeriodic (W : Density) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Function.Periodic F 1 ∧ ∀ x : Point, W x = F x

def continuousPeriodic (W : Density) : Prop :=
  ∃ F : ℝ → ℝ, Continuous F ∧ Function.Periodic F 1 ∧ ∀ x : Point, W x = F x

theorem core_smooth (W : Density) (h : smoothCore W) : smoothPeriodic W := by
  obtain ⟨F,c,δ,hd,hF,he,hc⟩ := h
  let g : ℝ → ℝ := fun x => F (Int.fract x)
  refine ⟨g,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    let n : ℤ := ⌊x⌋
    have h₁ : (n : ℝ) ≤ x := Int.floor_le x
    have h₂ : x < (n : ℝ)+1 := Int.lt_floor_add_one x
    have hf : ContDiff ℝ ∞ (fun y : ℝ => F (y - (n:ℝ))) :=
      hF.comp (contDiff_id.sub contDiff_const)
    refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (n:ℝ)-min δ 1 < x by
      linarith [lt_min hd zero_lt_one]) h₂] with y hy
    change F (Int.fract y) = F (y-(n:ℝ))
    rw [← Int.fract_sub_intCast y n]
    by_cases hl : 0 ≤ y-(n:ℝ)
    · rw [Int.fract_eq_self.mpr ⟨hl,by linarith [hy.2]⟩]
    · have hz : 0 ≤ y-(n:ℝ)+1 := by linarith [hy.1,min_le_right δ 1]
      have hr : y-(n:ℝ)+1 < 1 := by linarith
      rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨hz,hr⟩,
        hc _ (Or.inr (by linarith [hy.1,min_le_left δ 1])),hc _ (Or.inl (by linarith))]
  · intro x
    simp only [g,Int.fract_add_one]
  · intro x
    unfold g
    rw [he]
    rcases x.property.2.eq_or_lt with h|h
    · rw [h,Int.fract_one,hc 1 (Or.inr (by linarith)),hc 0 (Or.inl hd.le)]
    · rw [Int.fract_eq_self.mpr ⟨x.property.1,h⟩]

theorem core_continuous (W : Density) (h : smoothCore W) : continuousPeriodic W := by
  obtain ⟨F,hf,hp,he⟩ := core_smooth W h
  exact ⟨F,hf.continuous,hp,he⟩

end Spectral.Circle
