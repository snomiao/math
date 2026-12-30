import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The entropy constraint and the unique probability density
minimizing the limiting quotient for a fixed exposed test. -/

noncomputable section
open MeasureTheory Real Filter
namespace Spectral.EdgeEntropy

def ent (x : ℝ) : ℝ := x * Real.log x

theorem power {δ x : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) :
    x + δ * ent x ≤ x ^ (1+δ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [ent, Real.zero_rpow (show (1+δ) ≠ 0 by positivity)]
  rw [Real.rpow_add h,Real.rpow_one]
  have g := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h δ)
  rw [Real.log_rpow h] at g
  unfold ent
  linarith only [mul_le_mul_of_nonneg_left g hx]

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}

/-- The full cost before any limiting procedure. The density f
is the absolute value and n is the total negative mass. -/
theorem budget {δ ε n : ℝ} (hd : 0 < δ) (hp : 0 < ε)
    {f : D → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hi : Integrable (fun x => ent (f x)) μ)
    (hr : Integrable (fun x => (f x) ^ (1+δ)) μ)
    (mass : ∫ x, f x ∂μ = 1-ε+2*n)
    (norm : (∫ x, (f x) ^ (1+δ) ∂μ) ≤ 1) :
    2*n/ε + δ/ε * (∫ x, ent (f x) ∂μ) ≤ 1 := by
  have h := (integral_mono_ae (hf.add (hi.const_mul δ)) hr
    (hn.mono fun _ h => power hd h)).trans norm
  simp only [Pi.add_apply] at h
  rw [integral_add hf (hi.const_mul _), integral_const_mul, mass] at h
  field_simp
  linarith only [h]

theorem dual_strict {x : ℝ} (hx : 0 ≤ x) {a : ℝ} (hne : x ≠ exp a) :
    (a+1)*x - exp a < ent x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [ent] using exp_pos a
  have g : a-log x ≠ 0 := by
    intro e
    exact hne (by rw [sub_eq_zero.mp e,exp_log h])
  have d := mul_lt_mul_of_pos_right (Real.add_one_lt_exp g) h
  rw [exp_sub,exp_log h,div_mul_cancel₀ _ h.ne'] at d
  unfold ent
  linarith only [d]

theorem dual {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (a+1)*x - exp a ≤ ent x := by
  by_cases h : x = exp a
  · rw [h,ent,log_exp]
    exact le_of_eq (by ring)
  · exact (dual_strict hx h).le

/-- Relative entropy for a density compared with exp g.
The equality conclusion identifies the entire density. -/
theorem gibbs {f g : D → ℝ}
    (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hi : Integrable (fun x => ent (f x)) μ)
    (he : Integrable (fun x => exp (g x)) μ)
    (hg : Integrable (fun x => g x * f x) μ)
    (mass : ∫ x, f x ∂μ = ∫ x, exp (g x) ∂μ) :
    (∫ x, g x * f x ∂μ) ≤ (∫ x, ent (f x) ∂μ) ∧
    ((∫ x, g x * f x ∂μ) = (∫ x, ent (f x) ∂μ) ↔
      f =ᵐ[μ] fun x => exp (g x)) := by
  let d := fun x => g x * f x + f x - exp (g x)
  have id : Integrable d μ := (hg.add hf).sub he
  have h : d ≤ᵐ[μ] fun x => ent (f x) := by
    filter_upwards [hn] with x hx
    dsimp [d]
    linarith only [dual hx (g x)]
  have eq : ∫ x, d x ∂μ = ∫ x, g x * f x ∂μ := by
    unfold d
    have ha : Integrable (fun x => g x * f x + f x) μ := hg.add hf
    rw [integral_sub ha he, integral_add hg hf, mass, add_sub_cancel_right]
  rw [← eq]
  refine ⟨integral_mono_ae id hi h, ?_⟩
  rw [integral_eq_iff_of_ae_le id hi h]
  constructor
  · intro ha
    filter_upwards [hn,ha] with x hx ex
    dsimp [d] at ex ⊢
    by_contra ne
    linarith only [dual_strict hx ne,ex]
  · intro ha
    filter_upwards [ha] with x hx
    dsimp [d,ent] at hx ⊢
    rw [hx,log_exp]
    ring

/-- The supporting inequality for the exponential integral.
No exchange of differentiation and integration is assumed. -/
theorem support [TopologicalSpace D] [CompactSpace D]
    [OpensMeasurableSpace D] [IsFiniteMeasure μ] {g d : D → ℝ}
    (hg : Continuous g) (hd : Continuous d)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x, exp (g x) ∂μ) ≤ ∫ x, exp (g x + t*d x) ∂μ) :
    0 ≤ ∫ x, exp (g x) * d x ∂μ := by
  let G := fun (t : ℝ) x => exp (g x + t*d x) * d x
  have ct : Continuous G.uncurry := by
    unfold G Function.uncurry
    fun_prop
  have hc : Continuous (fun t => ∫ x, G t x ∂μ) := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) ct
      (isCompact_univ (X := D))
  have atzero : 0 ≤ ∫ x, G 0 x ∂μ := by
    apply ge_of_tendsto (hc.continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t hp hu
    change 0 < t at hp
    change t < 1 at hu
    have integr {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ia : Integrable (fun x => exp (g x)) μ := integr (by fun_prop)
    have ib : Integrable (fun x => exp (g x + t*d x)) μ := integr (by fun_prop)
    have ic : Integrable (G t) μ := integr (by unfold G; fun_prop)
    have he : (∫ x, exp (g x + t*d x) - exp (g x) ∂μ) ≤ ∫ x, t * G t x ∂μ := by
      apply integral_mono (ib.sub ia) (ic.const_mul _)
      intro x
      have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (-(t*d x)))
        (exp_pos (g x + t*d x)).le
      rw [← exp_add,add_neg_cancel_right] at hs
      change exp (g x + t*d x) - exp (g x) ≤ t*(exp (g x + t*d x)*d x)
      linarith only [hs]
    rw [integral_sub ib ia,integral_const_mul] at he
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (hmin t hp hu)).trans he) hp
  simpa [G] using atzero

/-- An exponential minimizer selects a maximizing square against
the density proportional to its own exponential. The set of squares
can have arbitrarily many points. -/
theorem exposes [TopologicalSpace D] [CompactSpace D] [OpensMeasurableSpace D]
    [IsFiniteMeasure μ] {a b : D → ℝ} {A c : ℝ} (hp : 0 < A)
    (ha : Continuous a) (hb : Continuous b)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x, exp (c - A*a x) ∂μ) ≤
        ∫ x, exp (c - A*((1-t)*a x+t*b x)) ∂μ) :
    (∫ x, b x * exp (c-A*a x) ∂μ) ≤ ∫ x, a x * exp (c-A*a x) ∂μ := by
  let g := fun x => c - A*a x
  let d := fun x => A*(a x-b x)
  have step : 0 ≤ ∫ x, exp (g x) * d x ∂μ := by
    apply support (by unfold g; fun_prop) (by unfold d; fun_prop)
    intro t ht hu
    have he : ∀ x, g x + t*d x = c-A*((1-t)*a x+t*b x) := by
      intro x
      unfold g d
      ring
    simp_rw [he]
    exact hmin t ht hu
  have eq : ∀ x, exp (g x) * d x =
      A * (a x * exp (c-A*a x) - b x * exp (c-A*a x)) := by
    intro x
    unfold g d
    ring
  have integr {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha' : Integrable (fun x => a x * exp (c-A*a x)) μ := integr (by fun_prop)
  have hb' : Integrable (fun x => b x * exp (c-A*a x)) μ := integr (by fun_prop)
  simp_rw [eq] at step
  rw [integral_const_mul,integral_sub ha' hb'] at step
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right step hp)

/-- Lower ratio at a given root. Equality forces the probability
density and the active test, including in the presence of ties. -/
theorem quotient {A κ X : ℝ} (ha : 0 < A) (hk : 0 < κ)
    {f a : D → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hi : Integrable (fun x => ent (f x)) μ)
    (he : Integrable (fun x => exp (1/κ-A*a x)) μ)
    (hg : Integrable (fun x => a x * f x) μ)
    (mass : ∫ x, f x ∂μ = 1)
    (root : ∫ x, exp (1/κ-A*a x) ∂μ = 1)
    (bound : (∫ x, a x * f x ∂μ) ≤ X)
    (hd : 0 < 1-κ*(∫ x, ent (f x) ∂μ)) :
    1/(κ*A) ≤ X/(1-κ*(∫ x, ent (f x) ∂μ)) ∧
    (1/(κ*A) = X/(1-κ*(∫ x, ent (f x) ∂μ)) ↔
      f =ᵐ[μ] (fun x => exp (1/κ-A*a x)) ∧ (∫ x, a x * f x ∂μ) = X) := by
  let g := fun x => 1/κ-A*a x
  have ed : ∀ x, g x * f x = (1/κ)*f x-A*(a x*f x) := by
    intro x
    dsimp [g]
    ring
  have step : Integrable (fun x => g x * f x) μ := by
    simp_rw [ed]
    exact (hf.const_mul _).sub (hg.const_mul _)
  have e := gibbs (g:=g) hf hn hi he step (mass.trans root.symm)
  simp_rw [ed] at e
  rw [integral_sub (hf.const_mul _) (hg.const_mul _),integral_const_mul,
    integral_const_mul,mass,mul_one] at e
  rw [← e.2,div_le_div_iff₀ (by positivity) hd, div_eq_div_iff (show κ*A ≠ 0 by positivity) hd.ne']
  have hle := e.1
  have h := mul_le_mul_of_nonneg_left bound ha.le
  field_simp at hle
  constructor
  · linarith only [hle,mul_le_mul_of_nonneg_left h hk.le]
  · constructor
    · intro h'
      have hr : ∫ x, a x * f x ∂μ = X := by
        apply le_antisymm bound
        apply le_of_mul_le_mul_left _ (mul_pos hk ha)
        linarith only [hle,h']
      refine ⟨?_,hr⟩
      rw [hr]
      field_simp
      linarith only [h']
    · rintro ⟨h',rfl⟩
      field_simp at h'
      linarith only [h']

end Spectral.EdgeEntropy
