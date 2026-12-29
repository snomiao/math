import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Positive scaling of the weak eigenvalue equation, with ordering
of the distinct positive levels up to and including the requested index. -/
noncomputable section
namespace Spectral
variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Zero V]
  (E : V → V → ℝ) (B : V → V → W →ₗ[ℝ] ℝ)

/-- No enumeration or spectral existence is built into this definition. -/
def Mode (w : W) (t : ℝ) : Prop :=
  ∃ u : V, u ≠ 0 ∧ ∀ v, E u v = t * B u v w

theorem mode_scale (w : W) (c t : ℝ) :
    Mode E B (c • w) t ↔ Mode E B w (t*c) := by
  unfold Mode
  simp only [map_smul, smul_eq_mul, mul_assoc]

/-- Finite initial segment of the distinct positive spectrum. Suitable for
separated ends, where every positive level is simple. -/
def Initial {n : ℕ} (w : W) (t : Fin n → ℝ) (last : Fin n) : Prop :=
  StrictMono t ∧ (∀ i, 0 < t i) ∧ (∀ i, Mode E B w (t i)) ∧
  ∀ z : ℝ, 0 < z → z ≤ t last → Mode E B w z → ∃ i, t i = z

theorem initial_scale {n : ℕ} {w : W} {t : Fin n → ℝ} {last : Fin n}
    (h : Initial E B w t last) {c : ℝ} (hc : 0 < c) :
    Initial E B (c • w) (fun i => t i / c) last := by
  obtain ⟨hm,hp,hs,ha⟩ := h
  refine ⟨fun i j hij => div_lt_div_of_pos_right (hm hij) hc,
    fun i => div_pos (hp i) hc, ?_, ?_⟩
  · intro i
    rw [mode_scale, div_mul_cancel₀ _ hc.ne']
    exact hs i
  · intro z hz hz' he
    rw [mode_scale] at he
    obtain ⟨i,hi⟩ := ha (z*c) (mul_pos hz hc) ((le_div_iff₀ hc).mp hz') he
    exact ⟨i,(div_eq_iff hc.ne').mpr hi⟩

variable {X : Type*} (ev : X → W →ₗ[ℝ] ℝ)

def Signed (w : W) : Prop := (∃ x, 0 < ev x w) ∧ ∃ y, ev y w < 0

def ratioCosts {n : ℕ} (m k : Fin n) (R : ℝ) : Set ℝ :=
  {r | ∃ (w : W) (t : Fin n → ℝ), Signed ev w ∧ Initial E B w t k ∧
    t k / t m = R ∧ ‖w‖ = r}

theorem ratio_infimum {n : ℕ} (m k : Fin n) (R : ℝ)
    (h : (ratioCosts E B ev m k R).Nonempty) :
    IsGLB (ratioCosts E B ev m k R) 0 ∧ 0 ∉ ratioCosts E B ev m k R := by
  obtain ⟨r,w,t,hw,ht,hr,_⟩ := h
  have wn : w ≠ 0 := by
    obtain ⟨x,hx⟩ := hw.1
    intro he
    rw [he,map_zero] at hx
    exact lt_irrefl _ hx
  have wp := norm_pos_iff.mpr wn
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro r ⟨v,s,_,_,_,rfl⟩
    exact norm_nonneg _
  · intro a ha
    by_contra! hp
    let c := a/(2*‖w‖)
    have hc : 0 < c := div_pos hp (by linarith)
    have hs : Signed ev (c • w) := by
      obtain ⟨⟨x,hx⟩,y,hy⟩ := hw
      refine ⟨⟨x,?_⟩,y,?_⟩
      · rw [map_smul, smul_eq_mul]
        exact mul_pos hc hx
      · rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg hc hy
    have hmem : ‖c • w‖ ∈ ratioCosts E B ev m k R := by
      refine ⟨c • w,fun i => t i / c,hs,initial_scale E B ht hc,?_,rfl⟩
      rw [div_div_div_cancel_right₀ hc.ne',hr]
    have e := ha hmem
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc] at e
    have q : c*‖w‖ = a/2 := by unfold c; field_simp
    linarith
  · rintro ⟨v,s,⟨⟨x,hx⟩,_⟩,_,_,hv⟩
    rw [norm_eq_zero.mp hv,map_zero] at hx
    exact lt_irrefl _ hx

end Spectral
