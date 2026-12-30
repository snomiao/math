import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimal support costs in the plane of the two sign masses.
This file treats the scalar consequences of the extremal description.
The spectral compactness and the classification of optimizers are
separate analytic results. -/

noncomputable section
open Set
namespace Spectral.EdgeFront

def cost (c p n : ℝ) : ℝ := c*p-n

/-- At two distinct parameters the supporting mass decreases
and the mean increases. -/
theorem tilt {c d p n q m : ℝ} (hc : 1 < c) (hd : c < d)
    (h : cost c p n < cost c q m) (k : cost d q m ≤ cost d p n) :
    q < p ∧ p-n < q-m := by
  unfold cost at *
  have hp : q < p := by
    by_contra! hle
    linarith only [h, k, mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hle)]
  exact ⟨hp, by linarith only [h, mul_pos (sub_pos.mpr hc) (sub_pos.mpr hp)]⟩

/-- The normal with first coordinate c gives the exact minimum
at its own mean. -/
theorem minimum {c p n q m : ℝ} (hc : 1 < c) (h : q-m = p-n)
    (opt : cost c p n ≤ cost c q m) :
    p+n ≤ q+m ∧ (p+n = q+m ↔ cost c p n = cost c q m) := by
  have eq : cost c q m - cost c p n = (c-1)*((q+m)-(p+n))/2 := by
    unfold cost
    rw [show m = q-p+n by linarith]
    ring
  have hp : 0 < c-1 := sub_pos.mpr hc
  constructor
  · by_contra! hw
    linarith only [eq, opt, mul_pos hp (sub_pos.mpr hw)]
  · constructor
    · intro hs
      rw [hs,sub_self,mul_zero,zero_div] at eq
      linarith
    · intro e
      have a : (c-1)*((q+m)-(p+n)) = 0 := by linarith
      exact (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left hp.ne')).symm

/-- Exact cost slack for passing from a negative value of the
support function to the prescribed balance at the same mean. -/
theorem slack {c p n : ℝ} (hc : 1 < c) :
    cost c p n < 0 ↔ p+n < (n-p)*(c+1)/(c-1) := by
  rw [lt_div_iff₀ (sub_pos.mpr hc)]
  unfold cost
  constructor <;> intro h <;> linarith

theorem balance {c p n : ℝ} (hc : 1 < c) (hn : p < n) :
    let a := (n-p)/(c-1)
    0 < a ∧ a-c*a = p-n ∧ a+c*a = (n-p)*(c+1)/(c-1) := by
  dsimp
  have ht := sub_pos.mpr hc
  exact ⟨div_pos (sub_pos.mpr hn) ht, by field_simp; ring, by ring⟩

/-- After contact with the half-plane of slope r, the mass
quotient is strictly smaller on both sides. -/
theorem ratio_compare {c d p n q m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : cost c p n < cost c q m) (k : cost d q m < cost d p n)
    (hqp : q < p) :
    (d ≤ m/q → n/p < m/q) ∧ (n/p ≤ c → m/q < n/p) := by
  unfold cost at *
  constructor
  · intro hdm
    rw [le_div_iff₀ hq] at hdm
    rw [div_lt_div_iff₀ hp hq]
    linarith only [mul_lt_mul_of_pos_left k hq,
      mul_le_mul_of_nonneg_left hdm (sub_nonneg.mpr hqp.le)]
  · intro hnc
    rw [div_le_iff₀ hp] at hnc
    rw [div_lt_div_iff₀ hq hp]
    linarith only [mul_lt_mul_of_pos_left h hp,
      mul_le_mul_of_nonneg_left hnc (sub_nonneg.mpr hqp.le)]

/-- The zero of the supporting line is the unique threshold.
The one-sided hypothesis follows by scaling just the positive mass. -/
theorem root {J : ℝ → ℝ} (cont : ContinuousOn J (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (lo : J x < 0) (hi : 0 < J y)
    (down : ∀ a b : ℝ, 0 < a → a < b → J b ≤ 0 → J a < 0) :
    ∃ t ∈ Ioo x y, J t = 0 ∧ ∀ q > (0:ℝ),
      (q < t ↔ J q < 0) ∧ (t < q ↔ 0 < J q) ∧ (q = t ↔ J q = 0) := by
  have hsub : Icc x y ⊆ Ioi (0:ℝ) := fun _ h => hx.trans_le h.1
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hxy.le
    (cont.mono hsub) (show (0:ℝ) ∈ Icc (J x) (J y) from ⟨lo.le, hi.le⟩)
  have hxt : x < t := ht.1.lt_of_ne (by intro h; rw [h,e] at lo; exact lt_irrefl _ lo)
  have hty : t < y := ht.2.lt_of_ne (by intro h; rw [← h,e] at hi; exact lt_irrefl _ hi)
  refine ⟨t, ⟨hxt, hty⟩, e, ?_⟩
  intro q hq
  rcases lt_trichotomy q t with h | rfl | h
  · have hn := down _ _ hq h e.le
    exact ⟨iff_of_true h hn, iff_of_false h.not_gt hn.not_gt,
      iff_of_false h.ne hn.ne⟩
  · simp [e]
  · have hp : 0 < J q := by
      by_contra! hn
      have ht' := down _ _ (hx.trans hxt) h hn
      linarith
    exact ⟨iff_of_false h.not_gt hp.not_gt, iff_of_true h hp,
      iff_of_false h.ne' hp.ne'⟩

/-- Both supporting inequalities are affine in the reciprocal
negative level. This includes arbitrary signs of the slopes. -/
def allowed (p n σ T : ℝ) (J K : ℝ → ℝ) : Set ℝ :=
  {u | 0 < u ∧ ∀ c > (1:ℝ),
     σ*u*J c ≤ c*p-n ∧ σ*T*u*K c ≤ c*n-p}

theorem interval (p n σ T : ℝ) (J K : ℝ → ℝ) :
    Convex ℝ (allowed p n σ T J K) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxp,hx⟩
  rcases hy with ⟨hyp,hy⟩
  simp only [smul_eq_mul]
  constructor
  · rcases ha.eq_or_lt with e | h
    · rw [← e, zero_add] at hab
      simpa [← e, hab] using hyp
    exact add_pos_of_pos_of_nonneg (mul_pos h hxp) (mul_nonneg hb hyp.le)
  intro c hc
  obtain ⟨h₁,h₂⟩ := hx c hc
  obtain ⟨h₃,h₄⟩ := hy c hc
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₃ hb,
      congrArg (fun z => z*(c*p-n)) hab]
  · linarith only [mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left h₄ hb,
      congrArg (fun z => z*(c*n-p)) hab]

end Spectral.EdgeFront
