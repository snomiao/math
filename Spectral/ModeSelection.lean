import Spectral.Pruefer
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Fourier selection near the full mean. The curvature is divided
by L², and x denotes the squared frequency. The Fourier expansion of
the second variation is an input. -/
noncomputable section
namespace Spectral.ModeSelection

def curvature (γ C x : ℝ) := γ/x + 1/(C-x)

def threshold (q : ℝ) := (q-1)/((q+1)*(2*q-1))

variable {γ C A B x q : ℝ}

/-- Exact convexity defect between any two squared frequencies. -/
theorem chord (ha : 0 < A) (hx : A < x) (hb : x < B) (hc : B < C) :
    (B-x)*curvature γ C A+(x-A)*curvature γ C B-(B-A)*curvature γ C x =
    (B-A)*(x-A)*(B-x)*(γ/(A*x*B)+1/((C-A)*(C-x)*(C-B))) := by
  have h₁ := ha.trans hx
  have h₂ := h₁.trans hb
  have h₃ := sub_pos.mpr (hx.trans (hb.trans hc))
  have h₄ := sub_pos.mpr (hb.trans hc)
  have h₅ := sub_pos.mpr hc
  unfold curvature
  field_simp
  ring

theorem between (hg : 0 ≤ γ) (ha : 0 < A) (hx : A < x) (hb : x < B) (hc : B < C) :
    curvature γ C x < max (curvature γ C A) (curvature γ C B) := by
  have h₁ := ha.trans hx
  have h₂ := h₁.trans hb
  have h₃ := sub_pos.mpr (hx.trans (hb.trans hc))
  have h₄ := sub_pos.mpr (hb.trans hc)
  have h₅ := sub_pos.mpr hc
  have h₆ := sub_pos.mpr (hx.trans hb)
  have l := sub_pos.mpr hx
  have r := sub_pos.mpr hb
  have e : 0 < (B-x)*curvature γ C A+(x-A)*curvature γ C B-(B-A)*curvature γ C x := by
    rw [chord ha hx hb hc]
    positivity
  apply lt_of_mul_lt_mul_left _ h₆.le
  linarith only [e,mul_le_mul_of_nonneg_left
    (le_max_left (curvature γ C A) (curvature γ C B)) r.le,
    mul_le_mul_of_nonneg_left
    (le_max_right (curvature γ C A) (curvature γ C B)) l.le]

theorem tail (hg : γ ≤ 1) (hc : 0 < C) (hx : C < x) :
    curvature γ C x < 0 := by
  have hx' := hc.trans hx
  have h := sub_pos.mpr hx
  unfold curvature
  rw [show C-x = -(x-C) by ring, div_neg]
  have g : γ/x ≤ 1/x := div_le_div_of_nonneg_right hg hx'.le
  linarith only [g,one_div_lt_one_div_of_lt h (show x-C < x by linarith only [hc])]

theorem crossing (hq : 2 ≤ q) (γ : ℝ) :
    curvature γ (q^2) 1 - curvature γ (q^2) ((q-1)^2) =
      (1-1/(q-1)^2)*(γ-threshold q) := by
  have h₁ : 0 < q-1 := by linarith
  have h₂ : 0 < q+1 := by linarith
  have h₃ : 0 < 2*q-1 := by linarith
  unfold curvature threshold
  rw [show q^2-1 = (q-1)*(q+1) by ring,
      show q^2-(q-1)^2 = 2*q-1 by ring]
  generalize he : 2*q-1 = t at h₃ ⊢
  field_simp
  rw [← he]
  ring

theorem critical_range (hq : 4 ≤ q) :
    0 < threshold q ∧ threshold q ≤ 3/35 := by
  have h₁ : 0 < q-1 := by linarith
  have h₂ : 0 < q+1 := by linarith
  have h₃ : 0 < 2*q-1 := by linarith
  unfold threshold
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [hq,sq_nonneg (q-4)]

theorem choice (hq : 2 < q) (γ : ℝ) :
    (curvature γ (q^2) 1 < curvature γ (q^2) ((q-1)^2) ↔ γ < threshold q) ∧
    (curvature γ (q^2) 1 = curvature γ (q^2) ((q-1)^2) ↔ γ = threshold q) ∧
    (curvature γ (q^2) ((q-1)^2) < curvature γ (q^2) 1 ↔ threshold q < γ) := by
  have h : 1 < (q-1)^2 := by nlinarith
  have hp : 0 < 1-1/(q-1)^2 := by
    have h₁ : 0 < (q-1)^2 := zero_lt_one.trans h
    exact sub_pos.mpr ((div_lt_iff₀ h₁).mpr (by simpa using h))
  have e := crossing hq.le γ
  constructor
  · rw [← sub_neg,e]
    exact ⟨fun a => sub_neg.mp (neg_of_mul_neg_right a hp.le),
      fun a => mul_neg_of_pos_of_neg hp (sub_neg.mpr a)⟩
  constructor
  · rw [← sub_eq_zero,e, mul_eq_zero, or_iff_right hp.ne',sub_eq_zero]
  · rw [← sub_pos,e, mul_pos_iff_of_pos_left hp,sub_pos]

/-- The nontied frequencies cannot carry mass at equality. -/
theorem concentration {ι : Type*} {M : ℝ} {w D : ι → ℝ}
    (hm : 0 < M) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, D i ≤ M)
    (sw : Summable w) (sd : Summable fun i => D i*w i)
    (unit : ∑' i, w i ≤ 1) (sharp : M ≤ ∑' i, D i*w i) :
    (∑' i, w i) = 1 ∧ ∀ i, D i < M → w i = 0 := by
  have b := sw.mul_left M
  have c : ∀ i, D i*w i ≤ M*w i := fun i => mul_le_mul_of_nonneg_right (hd i) (hw i)
  have h := sd.tsum_le_tsum c b
  rw [tsum_mul_left] at h
  have e := le_antisymm unit (le_of_mul_le_mul_left (by
    simpa only [mul_one] using sharp.trans h) hm)
  refine ⟨e,?_⟩
  intro i hi
  by_contra hne
  have d := sd.tsum_lt_tsum (i := i) c
    (mul_lt_mul_of_pos_right hi (lt_of_le_of_ne (hw i) (Ne.symm hne))) b
  rw [tsum_mul_left,e,mul_one] at d
  exact d.not_ge sharp

theorem excluded {q j : ℕ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 2 ≤ q)
    (hj : 1 < j) (hn : j ≠ q) (hk : j ≠ q-1) :
    curvature γ ((q:ℝ)^2) ((j:ℝ)^2) <
        max (curvature γ ((q:ℝ)^2) 1) (curvature γ ((q:ℝ)^2) (((q:ℝ)-1)^2)) := by
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have j1 : (1:ℝ) < j := by exact_mod_cast hj
  rcases lt_or_gt_of_ne hn with h|h
  · have hi : j+1 < q := by omega
    have h' : (j:ℝ)+1 < q := by exact_mod_cast hi
    exact between hg zero_lt_one (by nlinarith) (by nlinarith) (by nlinarith)
  · have h' : (q:ℝ) < j := by exact_mod_cast h
    apply lt_of_lt_of_le _ (le_max_left _ _)
    refine (tail hg' (by positivity) (by nlinarith)).trans ?_
    have : 0 < ((q:ℝ)^2) - 1 := by nlinarith
    unfold curvature
    positivity

end Spectral.ModeSelection
