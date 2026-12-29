import Spectral.GapTrial
import Spectral.DirichletIndex
import Spectral.Path
import Spectral.Exponent

/-! An arbitrary positive Dirichlet gap at prescribed mean and exact
total variation. Counting is by distinct positive classical levels. -/
noncomputable section
open Set MeasureTheory
namespace Spectral.Dirichlet
open Circle

def hasGap (a : ℝ) (W : Density) (m n : ℕ) (G : ℝ) : Prop :=
  ∃ x y, atIndex (spectrum a W) m x ∧ atIndex (spectrum a W) n y ∧ y-x = G

theorem gap_pos {a G : ℝ} {m n : ℕ} {W : Density} (hmn : m < n)
    (h : hasGap a W m n G) : 0 < G := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact sub_pos.mpr (hx.lt hy hmn)

theorem gap_of_rho {a G : ℝ} {m n : ℕ} {W : Density} (ha : 0 < a)
    (hm : 0 < rho (form a W) m)
    (he : G*rho (form a W) m*rho (form a W) n + rho (form a W) n - rho (form a W) m = 0) :
    hasGap a W m n G := by
  have hn : 0 < rho (form a W) n := by
    refine (rho_nonneg (test_bounded _ volume (continuous_vector ha) W) n).lt_of_ne ?_
    intro h
    rw [← h] at he
    linarith only [he,hm]
  refine ⟨_,_,classical_index ha hm,classical_index ha hn,?_⟩
  field_simp
  linarith only [he]

theorem gap_recovery {a G s R : ℝ} {m n : ℕ} (ha : 0 < a) (hG : 0 < G)
    (hn : m < n) (hR : |s| < R) :
    ∃ W : Density, smoothCore W ∧ changes W ∧ mass W = s ∧ variation W = R ∧
      hasGap a W m n G := by
  obtain ⟨b,hb,h⟩ := make_trials ha hR m n
  obtain ⟨q,hq,hq',h₁,h₂⟩ := choose_gap_parameter hG hb
  obtain ⟨V,W,hv,hw⟩ := h q hq (by linarith)
  have hδ := loss_small hq hq'
  have hm := Nat.lt_succ_self m
  have hmn := hn.trans (Nat.lt_succ_self n)
  let f := fun i t => rho (form a (mix V W t)) i
  let g := fun t => G*f m t*f n t + f n t - f m t
  have hf (i : ℕ) : Continuous (f i) :=
    (continuous_rho (continuous_vector ha) i).comp
      (show Continuous (mix V W) by unfold mix; fun_prop)
  have hg : Continuous g :=
    (((continuous_const.mul (hf m)).mul (hf n)).add (hf n)).sub (hf m)
  have h₀ : g 0 < 0 := by
    simp only [g,f,mix,sub_zero,zero_smul,one_smul,add_zero]
    exact gap_wide hG (mul_pos hb hq) hδ h₁ (hv.earlier ha hb hm) (hv.later hb hq hn)
  have h₃ : 0 < g 1 := by
    simp only [g,f,mix,sub_self,zero_smul,one_smul,zero_add]
    exact gap_narrow hG (mul_pos hb hq) hδ h₂ (hw.cap hb hq m) (hw.earlier ha hb hmn)
      (hw.earlier ha hb (Nat.lt_succ_self n))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨h₀.le,h₃.le⟩)
  have hp := GapTrial.path ha hb hq hδ hn hv hw ht
  obtain ⟨_,_,hV⟩ := hv.model
  obtain ⟨_,_,hW⟩ := hw.model
  have hal := compatible hV.ends hW.ends
  obtain ⟨hi,hc⟩ := path_cost hal hV.integral hW.integral hV.cost hW.cost ht
  refine ⟨mix V W t,(hV.regular.smul _).add (hW.regular.smul _),
    both_signs ?_,hi,hc,gap_of_rho ha hp eq⟩
  rwa [hi,hc]

def gapCosts (C : Density → Prop) (a : ℝ) (m n : ℕ) (G h : ℝ) : Set ℝ :=
  {r | ∃ M : Density, C M ∧ changes M ∧ mass M = h ∧ hasGap a (-M) m n G ∧ variation M = r}

theorem gap_range {a G : ℝ} {m n : ℕ} (ha : 0 < a) (hmn : m < n)
    (h : ℝ) (C : Density → Prop) (hC : ∀ M, smoothCore M → C M) :
    gapCosts C a m n G h = if 0 < G then Ioi |h| else ∅ := by
  split_ifs with hG
  · ext r
    constructor
    · rintro ⟨M,_,hs,hm,_,rfl⟩
      exact hm ▸ strict_mean hs
    · intro hr
      obtain ⟨W,hw,hs,hm,hv,hg⟩ :=
        gap_recovery (s := -h) (R := r) ha hG hmn (by rwa [abs_neg])
      refine ⟨-W,hC _ hw.neg,changes_flip hs,?_,?_,?_⟩
      · rw [mass_neg,hm,neg_neg]
      · rwa [neg_neg]
      · rw [variation_neg,hv]
  · apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_,_,_,_,hgap,_⟩
    exact hG (gap_pos hmn hgap)

theorem cm_gap {m n : ℕ} {G : ℝ} (hmn : m < n) (hG : 0 < G) (h : ℝ) :
    let S := gapCosts smooth (1/2) m n G h
    S = Ioi |h| ∧ IsGLB S |h| ∧ |h| ∉ S := by
  dsimp only
  rw [gap_range (by norm_num : (0:ℝ) < 1/2) hmn h smooth core_regular,if_pos hG]
  exact ⟨rfl,isGLB_Ioi,by simp⟩

end Spectral.Dirichlet
