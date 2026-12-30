import Spectral.ModeReflection

/-! Algebra of the higher critical phases. Coefficient extractions
and the finite field and ball calculations in the manuscript are
inputs. The comparison applies at any critical index. -/
noncomputable section
open Set
namespace Spectral.Resonance

theorem denominators {M E C B x : ℝ}
    (normal : (M-E)*(C-1) = 1) (cross : E*C = M*B)
    (hx : x ≠ 0) (hn : C-x ≠ 0) :
    M-(E/x+1/(C-x)) = M*(x-1)*(B-x)/(x*(C-x)) := by
  field_simp
  linarith only [cross,congrArg (· * x) cross, congrArg (· * x) normal]

/-- At n = q or -q the product equation determines the new
coefficient of the weight independently of the resonant square. -/
theorem resonant {L n u v : ℝ} (hl : 0 < L) (hn : n ≠ 0) :
    ∃! h : ℝ, L*(u+n*h)+v = 0 := by
  have ne : L*n ≠ 0 := mul_ne_zero hl.ne' hn
  refine ⟨-(L*u+v)/(L*n),?_,?_⟩
  · field_simp
    ring
  · intro h eq
    apply (eq_div_iff ne).mpr
    linarith only [eq]

theorem projection {D E : ℝ} (he : E < D) (g : ℝ) :
    ∃! s : ℝ, g + 2*(E-D)*s = 0 := by
  have ne : 2*(D-E) ≠ 0 := (show 0 < 2*(D-E) from
    mul_pos (by norm_num) (sub_pos.mpr he)).ne'
  refine ⟨g/(2*(D-E)),?_,?_⟩
  · linarith only [div_mul_cancel₀ g ne]
  · intro s h
    exact (eq_div_iff ne).mpr (by linarith only [h])

def S (P Q u v α b : ℝ) := P*v+Q*u+2*α*(2*(P+Q)*b+Q^2)

def H (P Q u v α b C : ℝ) :=
  2*(P+Q)*(C+2*α*v+4*α^2*b)+(u-v+2*α*Q)^2

variable {P Q : ℝ}

theorem first (hp : 0 < P) (hq : 0 < Q) (u v α b : ℝ) :
    let t := Q/(P+Q)
    S P Q u v α b/(2*(P+Q)) =
      (u*t+v*(1-t))/2+α*(2*b+Q*t) := by
  dsimp [S]
  field_simp
  ring

theorem second (hp : 0 < P) (hq : 0 < Q) (u v α b C : ℝ) :
    let t := Q/(P+Q)
    H P Q u v α b C/(8*(P+Q)) =
      C/4+α*((u*t+v*(1-t))/2)+α^2*(b+Q*t-(P+Q)*t^2/2)+((u-v)/2)^2/(2*(P+Q)) := by
  dsimp [H]
  field_simp
  ring

theorem shift {β : ℝ} (hp : 0 < P) (hq : 0 < Q) (u v α b : ℝ)
    (agree : 0 < S P Q u v α b*β) :
    -S P Q u v α b/(2*(P+Q)*β) < 0 := by
  rcases mul_pos_iff.mp agree with e|e
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos e.1) (mul_pos (by positivity) e.2)
  · exact div_neg_of_pos_of_neg (neg_pos.mpr e.1) (mul_neg_of_pos_of_neg (by positivity) e.2)

/-- Positive second derivative of the phase value gives a switch
between the two even profiles, including both at equality. -/
theorem endpoints {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc (-1) 1))
    (der : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt f (g x) x)
    (inc : StrictMonoOn g (Icc (-1) 1))
    {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    f x < max (f (-1)) (f 1) := by
  have h := Ioo_subset_Icc_self hx
  rcases le_total (g x) 0 with sign|sign
  · have dec : StrictAntiOn f (Icc (-1) x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cf.mono (Icc_subset_Icc_right hx.2.le))
      rw [interior_Icc]
      intro t ht
      have m : t ∈ Ioo (-1:ℝ) 1 := ⟨ht.1,ht.2.trans hx.2⟩
      rw [(der t m).deriv]
      exact (inc (Ioo_subset_Icc_self m) h ht.2).trans_le sign
    exact (dec (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1).trans_le
      (le_max_left _ _)
  · have mono : StrictMonoOn f (Icc x 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cf.mono (Icc_subset_Icc_left hx.1.le))
      rw [interior_Icc]
      intro t ht
      have m : t ∈ Ioo (-1:ℝ) 1 := ⟨hx.1.trans ht.1,ht.2⟩
      rw [(der t m).deriv]
      exact sign.trans_lt (inc h (Ioo_subset_Icc_self m) ht.1)
    exact (mono (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2).trans_le
      (le_max_right _ _)

end Spectral.Resonance
