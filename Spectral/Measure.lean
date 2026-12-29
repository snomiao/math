import Mathlib.Analysis.InnerProductSpace.Continuous
import Spectral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Signed inputs are represented by two probability measures with
positive coefficients. For the sharp pair they are disjoint Dirac masses. -/
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set
namespace Spectral
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : X → H)

def weight (P N : ℝ) (μ ν : Measure X) (u : H) : ℝ :=
  P * (∫ x, ⟪u,K x⟫_ℝ ^ 2 ∂μ) - N * (∫ x, ⟪u,K x⟫_ℝ ^ 2 ∂ν)

def measureBudget (s r : ℝ) : Prop :=
  ∃ (P N : ℝ) (μ ν : Measure X), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  0 < P ∧ 0 < N ∧ P-N = s ∧ P+N = r ∧ dominant (weight K P N μ ν)

theorem measure_to_budget [Nonempty X] (hK : Continuous K) {s r : ℝ}
    (h : measureBudget K s r) : budget K s r := by
  obtain ⟨P,N,μ,ν,hμ,hν,hp,hn,h₁,h₂,hd⟩ := h
  refine ⟨P,N,_,hp,hn,h₁,h₂,hd,?_⟩
  intro u
  let f : X → ℝ := fun x => ⟪u,K x⟫_ℝ ^ 2
  have hc : Continuous f := (continuous_const.inner hK).pow 2
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨y,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have htop : (∫ z, f z ∂μ) ≤ f x := by
    calc
      _ ≤ ∫ _z, f x ∂μ := integral_mono
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (integrable_const _) (fun z => hmax (mem_univ z))
      _ = f x := by simp
  have hbot : f y ≤ ∫ z, f z ∂ν := by
    calc
      _ = ∫ _z, f y ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (fun z => hmin (mem_univ z))
  exact ⟨x,y,sub_le_sub (mul_le_mul_of_nonneg_left htop hp.le)
    (mul_le_mul_of_nonneg_left hbot hn.le)⟩

theorem measure_minimum [T1Space X] {g d s : ℝ} (hg : 0 < g) (hd : 0 ≤ d)
    (hD : 0 < g^2-d^2) (hs : g*s < 1) (hK : Continuous K)
    (diag : ∀ x, ⟪K x,K x⟫_ℝ = g) (cross : ∀ x y, d ≤ ⟪K x,K y⟫_ℝ)
    (x y : X) (hxy : ⟪K x,K y⟫_ℝ = d) :
    IsLeast {r | measureBudget K s r} (radius g (g^2-d^2) s) := by
  letI : Nonempty X := ⟨x⟩
  constructor
  · obtain ⟨h,eq⟩ := radius_data hD hs
    rw [abs_lt] at h
    let R := radius g (g^2-d^2) s
    let P := (R+s)/2
    let N := (R-s)/2
    have hp : 0 < P := by unfold P R; linarith [h.1]
    have hn : 0 < N := by unfold N R; linarith [h.2]
    have e : score g d P N = 1 := by
      unfold score P N R
      linarith only [eq]
    refine ⟨P,N,Measure.dirac x,Measure.dirac y,inferInstance,inferInstance,hp,hn,?_,?_,?_⟩
    · unfold P N; ring
    · change P + N = R
      unfold P N; ring
    · have hpair : weight K P N (Measure.dirac x) (Measure.dirac y) = pair (K x) (K y) P N := by
        funext u
        simp [weight, pair]
      rw [hpair]
      exact two_point_sharp _ _ (diag x) (diag y) hxy hg hp hn.le e
  · exact fun _ hr => (variation_bound K diag cross hg hd hD (measure_to_budget K hK hr)).2

end Spectral
