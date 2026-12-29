import Spectral.Chain
import Spectral.Prescribe
import Spectral.GapCompare

/-! From the local signed models to smooth trials of exactly the
desired mean and variation. -/
noncomputable section
open Set MeasureTheory Module Submodule
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

structure GapTrial (a s R b q : ℝ) (l r : Point) (k : ℕ) (W : Density) : Prop where
  model : ∃ Q, Band a l r k q (q*(1-2*q^2)) Q ∧
    Prescribed a s R (b*q*q^2) l r (fun u => b*Q u) W

variable {a s R b q : ℝ} {l r : Point} {k : ℕ} {W : Density}

theorem Band.at_zero {p : ℝ} {Q : Space → ℝ} (h : Band a l r k q p Q) : Q 0 = 0 := by
  obtain ⟨E,_,lo⟩ := h.lower
  obtain ⟨S,_,hi⟩ := h.upper
  exact le_antisymm (by simpa using hi 0 (zero_mem _) 0 (zero_mem _))
    (by simpa using lo 0 (zero_mem E))

namespace GapTrial

theorem lower (h : GapTrial a s R b q l r k W) (hb : 0 < b) :
    ∃ E, Window a l r E k ∧ ∀ u ∈ E, b*q*(1-3*q^2)*⟪u,u⟫_ℝ ≤ form a W u := by
  obtain ⟨Q,hq,hw⟩ := h.model
  obtain ⟨E,hE,he⟩ := hq.lower
  refine ⟨E,hE,fun u hu => ?_⟩
  have h₁ := (abs_le.mp (hw.bound u)).1
  linarith only [h₁,mul_le_mul_of_nonneg_left (he u hu) hb.le]

theorem earlier (h : GapTrial a s R b q l r k W) (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} (hm : m < k) : b*q*(1-3*q^2) ≤ rho (form a W) m := by
  obtain ⟨E,hE,he⟩ := h.lower hb
  exact rho_lower (test_bounded _ volume (continuous_vector ha) W) E (by rw [hE.dim]; exact hm) he

theorem cap (h : GapTrial a s R b q l r k W) (hb : 0 < b) (hu : 0 < q)
    (m : ℕ) : rho (form a W) m ≤ b*q*(1+q^2) := by
  obtain ⟨Q,hq,hw⟩ := h.model
  refine rho_upper ⟨by positivity,⊥,inferInstance,by simp,fun u _ => ?_⟩
  have h₁ := (abs_le.mp (hw.bound u)).2
  linarith only [h₁,mul_le_mul_of_nonneg_left (hq.control hu.le u) hb.le]

theorem later (h : GapTrial a s R b q l r k W) (hb : 0 < b) (hu : 0 < q)
    {n : ℕ} (hn : k ≤ n) : rho (form a W) n ≤ b*q*q^2 := by
  obtain ⟨Q,hq,hw⟩ := h.model
  obtain ⟨S,hS,he⟩ := hq.outside
  refine rho_upper ⟨by positivity,S,hS.finite,hS.dim.le.trans hn,fun u hv => ?_⟩
  have h₁ := (abs_le.mp (hw.bound u)).2
  linarith only [h₁,mul_le_mul_of_nonneg_left (he u hv) hb.le]

theorem small (h : GapTrial a s R b q l r k W) {u : Space} (hu : blank a l r u) :
    -(b*q*q^2*⟪u,u⟫_ℝ) ≤ form a W u := by
  obtain ⟨Q,hq,hw⟩ := h.model
  have e := hq.local_eq 0 u hu
  rw [zero_add,hq.at_zero] at e
  simpa only [e,mul_zero,sub_zero] using (abs_le.mp (hw.bound u)).1

theorem path {V : Density} {m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hδ : q^2 < 1/16) (hmn : m < n)
    (hv : GapTrial a s R b q quarter middle (m+1) V)
    (hw : GapTrial a s R b q middle lastQuarter (n+1) W)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < rho (form a (mix V W t)) m := by
  have hc := continuous_vector ha
  have hh := test_bounded _ volume hc (mix V W t)
  have hz := mul_pos hb hq
  apply lt_of_lt_of_le (show 0 < b*q/4 by positivity)
  rcases le_total (1/2) t with h|h
  · obtain ⟨E,hE,h₁⟩ := hw.lower hb
    apply rho_lower hh E (by rw [hE.dim]; omega)
    intro u hu
    rw [mix,test_affine hc,add_comm]
    exact mix_positive hz hδ real_inner_self_nonneg h ht.2 (h₁ u hu)
      (hv.small (after_blank (hE.vanishes u hu)))
  · obtain ⟨E,hE,h₁⟩ := hv.lower hb
    apply rho_lower hh E (by rw [hE.dim]; omega)
    intro u hu
    rw [mix,test_affine hc]
    have e := mix_positive hz hδ (real_inner_self_nonneg (x := u)) (t := 1-t)
      (by linarith) (by linarith [ht.1]) (h₁ u hu)
      (hw.small (before_blank (hE.vanishes u hu)))
    rwa [sub_sub_cancel] at e

end GapTrial

theorem make_trials (ha : 0 < a) (hR : |s| < R) (m n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      ∃ V W, GapTrial a s R b q quarter middle (m+1) V ∧
        GapTrial a s R b q middle lastQuarter (n+1) W := by
  obtain ⟨C,hC,h⟩ := chains ha (m+1) first_half
  obtain ⟨D,hD,h'⟩ := chains ha (n+1) second_half
  let b := (R-|s|)/(2*(C+D+1))
  have hb : 0 < b := div_pos (sub_pos.mpr hR) (by positivity)
  have eq : b*(2*(C+D+1)) = R-|s| := div_mul_cancel₀ _ (by positivity)
  have smallC : 2*(|b| * C) < R-|s| := by
    rw [abs_of_pos hb]
    linarith only [eq,hb,mul_nonneg hb.le hD]
  have smallD : 2*(|b| * D) < R-|s| := by
    rw [abs_of_pos hb]
    linarith only [eq,hb,mul_nonneg hb.le hC]
  refine ⟨b,hb,?_⟩
  intro q hq hu
  obtain ⟨Q,hq₁,hq₂⟩ := h q hq.le hu
  obtain ⟨T,ht₁,ht₂⟩ := h' q hq.le hu
  have he : 0 < b*q*q^2 := by positivity
  obtain ⟨V,hv⟩ := prescribe ha he le_rfl second_half.le smallC (hq₂.scale ha b)
  obtain ⟨W,hw⟩ := prescribe ha he first_half.le le_rfl smallD (ht₂.scale ha b)
  exact ⟨V,W,⟨Q,hq₁,hv⟩,⟨T,ht₁,hw⟩⟩

end Spectral.Dirichlet
