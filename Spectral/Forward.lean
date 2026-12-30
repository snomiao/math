import Spectral.Gap
import Spectral.Ratio

/-! Forward ranges with prescribed costs. The two witnesses need not
be the same weight. Positive levels use zero-based indices. -/
noncomputable section
open Set
open scoped ENNReal
namespace Spectral.Dirichlet
open Circle

def forwardSet (a : ℝ) (m n : ℕ) (C : Density → Prop)
    (observable : ℝ → Density → ℕ → ℕ → ℝ → Prop) : Set ℝ :=
  {z | ∃ W : Density, C W ∧ changes W ∧ observable a W m n z}

/-- Both ranges at exact mean and exact total variation for the equation
-u'' + a²u = λ W u. The regularity class must contain smooth weights
equal to a common constant near the two ends. -/
theorem forward_fixed {a s r : ℝ} {m n : ℕ} (ha : 0 < a)
    (hmn : m < n) (hr : |s| < r) (C : Density → Prop)
    (hC : ∀ W, smoothCore W → C W) :
    let A := fun W => C W ∧ mass W = s ∧ variation W = r
    forwardSet a m n A hasRatio = Ioi 1 ∧ forwardSet a m n A hasGap = Ioi 0 := by
  dsimp only
  constructor
  · ext z
    constructor
    · rintro ⟨W,_,_,hz⟩
      exact ratio_gt hmn hz
    · intro hz
      obtain ⟨W,hw,hs,hm,hv,hp,he⟩ :=
        ratio_recovery ha (show 1 < z from hz) hmn s (sub_pos.mpr hr)
      refine ⟨W,⟨hC _ hw,hm,?_⟩,hs,ratio_of_rho ha hz hp he⟩
      rw [hv]
      ring
  · ext z
    constructor
    · rintro ⟨W,_,_,hz⟩
      exact gap_pos hmn hz
    · intro hz
      obtain ⟨W,hw,hs,hm,hv,hg⟩ :=
        gap_recovery ha (show 0 < z from hz) hmn hr
      exact ⟨W,⟨hC _ hw,hm,hv⟩,hs,hg⟩

/-- The forward ratio range at mean zero is independent of a positive
exact Lᵖ budget, including the sup norm. -/
theorem forward_zero_ratio (p : ℝ≥0∞) [Fact (1 ≤ p)] {a r : ℝ}
    {m n : ℕ} (ha : 0 < a) (hmn : m < n) (hr : 0 < r) :
    forwardSet a m n (fun W => smooth W ∧ mass W = 0 ∧ lpCost p W = r)
      hasRatio = Ioi 1 := by
  ext z
  constructor
  · rintro ⟨W,_,_,hz⟩
    exact ratio_gt hmn hz
  · intro hz
    have h := exponent_range p ha hmn (show 1 < z from hz)
      (fun W => smoothCore W ∧ mass W = 0) (fun _ h h0 => ⟨h,h0⟩)
    have hmemb : r ∈ values (fun W => smoothCore W ∧ mass W = 0)
        (lpCost p) a m n z := by rw [h]; exact hr
    obtain ⟨M,⟨hm,h0⟩,hc,hs,he⟩ := hmemb
    refine ⟨-M,⟨core_regular _ hm.neg,?_,?_⟩,changes_flip hc,hs⟩
    · rw [mass_neg,h0,neg_zero]
    · rw [lp_neg,he]

end Spectral.Dirichlet
