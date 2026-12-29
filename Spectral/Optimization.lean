import Spectral.Recovery

/-! Finite-dimensional steps of the well and support arguments.
The fixed-point property is a hypothesis, used only for the clipped map. -/
open Set
noncomputable section
namespace Spectral

variable {ι : Type*}

def clip (a b z : ι → ℝ) (i : ι) : ℝ := max (a i) (min (b i) (z i))

def FixedPointBox (a b : ι → ℝ) : Prop :=
  ∀ g : (ι → ℝ) → (ι → ℝ), ContinuousOn g (Icc a b) →
    MapsTo g (Icc a b) (Icc a b) → ∃ x ∈ Icc a b, g x = x

theorem box_zero (a b : ι → ℝ) (hab : ∀ i, a i < b i) (fp : FixedPointBox a b)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : ContinuousOn f (Icc a b))
    (lo : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i < 0)
    (hi : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 < f x i) :
    ∃ x ∈ Icc a b, ∀ i, f x i = 0 := by
  let g := fun x => clip a b (x - f x)
  have gc : ContinuousOn g (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.inf continuousOn_const
    exact (continuous_apply i).comp_continuousOn (continuousOn_id.sub hf)
  have gm : MapsTo g (Icc a b) (Icc a b) := by
    intro x _
    exact ⟨fun i => le_max_left _ _, fun i => max_le (hab i).le (min_le_left _ _)⟩
  obtain ⟨x,hx,he⟩ := fp g gc gm
  refine ⟨x,hx,?_⟩
  intro i
  have ei : max (a i) (min (b i) (x i - f x i)) = x i := congrFun he i
  rcases lt_trichotomy (f x i) 0 with h|h|h
  · have hxb : x i < b i := lt_of_le_of_ne (hx.2 i)
      (fun e => (hi x hx i e).not_ge h.le)
    have hh : x i < min (b i) (x i - f x i) := lt_min hxb (by linarith)
    exact ((hh.trans_le (le_max_right (a i) _)).ne ei.symm).elim
  · exact h
  · have hax : a i < x i := lt_of_le_of_ne (hx.1 i)
      (fun e => (lo x hx i e.symm).not_ge h.le)
    have hh : max (a i) (min (b i) (x i - f x i)) < x i :=
      max_lt hax ((min_le_right _ _).trans_lt (by linarith))
    exact (hh.ne ei).elim

/-- Strictly ordered threshold boxes enforce the count on each face.
The three errors are a quarter of the minimum spacing. -/
theorem threshold_separation {x y p q e : ℝ} (he : 0 < e) (gap : 4*e ≤ y-x)
    (px : |p-x| ≤ e) (qy : |q-y| ≤ e) : p + e < q := by
  rw [abs_le] at px qy
  linarith

/-- Minimum total cost on a nodal partition with a compensating mass. -/
theorem nodal_cost (C s : ℝ) (hc : 0 ≤ C) :
    IsLeast {r : ℝ | ∃ P N : ℝ, C ≤ P ∧ 0 ≤ N ∧ P - N = s ∧ r = P + N}
      (max |s| (2*C-s)) := by
  constructor
  · by_cases h : s ≤ C
    · refine ⟨C,C-s,le_rfl,by linarith,by ring,?_⟩
      rw [max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩ : |s| ≤ 2*C-s)]
      ring
    · refine ⟨s,0,by linarith,le_rfl,by ring,?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ s), max_eq_left (by linarith : 2*C-s ≤ s)]
      ring
  · rintro _ ⟨P,N,hP,hN,rfl,rfl⟩
    apply max_le
    · rw [abs_le]; constructor <;> linarith
    · linarith

/-- Quantitative exclusion of nearby support points. Here B bounds
the coefficient of the second-variation remainder. -/
theorem support_separation {d σ B J : ℝ} (hd : 0 < d) (hs : 0 < σ) (hb : 0 < B)
    (maximal : J ≤ 0) (estimate : |J-2*σ*d| ≤ B*d*Real.sqrt d) :
    (2*σ/B)^2 ≤ d := by
  have e : 2*σ ≤ B*Real.sqrt d := by
    apply le_of_mul_le_mul_right _ hd
    linarith [(abs_le.mp estimate).1]
  have he : 2*σ/B ≤ Real.sqrt d := (div_le_iff₀ hb).mpr (by linarith)
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (Real.sq_sqrt hd.le)

/-- Pointwise sharpness of a ratio is equivalent to the vanishing maximum
of a difference, for positive denominators. -/
theorem ratio_test {A B : ι → ℝ} (hb : ∀ x, 0 < B x) (y : ι) :
    (∀ x, A x / B x ≤ A y / B y) ↔
    (∀ x, A x - (A y / B y) * B x ≤ 0) := by
  simp only [div_le_iff₀ (hb _), sub_nonpos]

end Spectral
