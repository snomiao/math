import Spectral.DirichletIndex
import Spectral.Bracket
import Spectral.Exponent

/-! Full ranges of costs for prescribed positive Dirichlet ratios.
The potential M enters with the Camassa–Holm sign
y'' = a² y + λ M y. All indices start at zero in this file. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Spectral.Dirichlet
open Circle

def values (C : Density → Prop) (J : Density → ℝ)
    (a : ℝ) (m n : ℕ) (R : ℝ) : Set ℝ :=
  {r | ∃ M : Density, C M ∧ changes M ∧ hasRatio a (-M) m n R ∧ J M = r}

theorem impossible {a R : ℝ} {m n : ℕ} (hmn : m < n) (hR : R ≤ 1)
    (C : Density → Prop) (J : Density → ℝ) : values C J a m n R = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,_,_,h,_⟩
  exact hR.not_gt (ratio_gt hmn h)

theorem fixed_range {a R : ℝ} {m n : ℕ} (ha : 0 < a) (hmn : m < n) (hR : 1 < R)
    (h : ℝ) (C : Density → Prop) (hC : ∀ M, smoothCore M → C M) :
    values (fun M => C M ∧ mass M = h) variation a m n R = Ioi |h| := by
  ext r
  constructor
  · rintro ⟨M,⟨_,hm⟩,hs,_,rfl⟩
    exact hm ▸ strict_mean hs
  · intro hr
    obtain ⟨W,hw,hs,hm,hv,hp,he⟩ := ratio_recovery ha hR hmn (-h) (sub_pos.mpr hr)
    refine ⟨-W,⟨hC _ hw.neg,by rw [mass_neg,hm,neg_neg]⟩,changes_flip hs,?_,?_⟩
    · rw [neg_neg]
      exact ratio_of_rho ha hR hp he
    · rw [variation_neg,hv,abs_neg]
      ring

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem exponent_range {a R : ℝ} {m n : ℕ} (ha : 0 < a) (hmn : m < n) (hR : 1 < R)
    (C : Density → Prop) (hC : ∀ M, smoothCore M → mass M = 0 → C M) :
    values C (lpCost p) a m n R = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨M,_,hs,_,rfl⟩
    exact lp_pos p hs
  · intro hr
    obtain ⟨W,hw,hs,hm,_,hp,he⟩ := ratio_recovery ha hR hmn 0 zero_lt_one
    let c := r/lpCost p W
    have hc : 0 < c := div_pos hr (lp_pos p hs)
    have h₀ : mass (-(c • W)) = 0 := by
      rw [mass_neg]
      change -(∫ x, c*W x) = 0
      rw [integral_const_mul]
      change -(c*mass W) = 0
      rw [hm,mul_zero,neg_zero]
    refine ⟨-(c • W),hC _ (hw.smul c).neg h₀,changes_flip (changes_mul hs hc),?_,?_⟩
    · rw [neg_neg]
      apply ratio_of_rho ha hR
      · rw [rho_mul ha hc]
        exact mul_pos hc hp
      · rw [rho_mul ha hc,rho_mul ha hc,he,mul_left_comm]
    · rw [lp_neg,lp_smul,abs_of_pos hc]
      exact div_mul_cancel₀ _ (lp_pos p hs).ne'

theorem cm_fixed_mean {m n : ℕ} {R : ℝ} (hmn : m < n) (hR : 1 < R) (h : ℝ) :
    let S := values (fun M => smooth M ∧ mass M = h) variation (1/2) m n R
    S = Ioi |h| ∧ IsGLB S |h| ∧ |h| ∉ S := by
  dsimp only
  rw [fixed_range (by norm_num : (0:ℝ) < 1/2) hmn hR h smooth core_regular]
  exact ⟨rfl,isGLB_Ioi,by simp⟩

theorem cm_ratio {m n : ℕ} {R : ℝ} (hmn : m < n) (hR : 1 < R) :
    let S := values smooth (lpCost p) (1/2) m n R
    S = Ioi 0 ∧ IsGLB S 0 ∧ 0 ∉ S := by
  dsimp only
  rw [exponent_range p (by norm_num : (0:ℝ) < 1/2) hmn hR smooth (fun M h _ => core_regular M h)]
  exact ⟨rfl,isGLB_Ioi,by simp⟩

end Spectral.Dirichlet
