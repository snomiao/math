import Spectral.Measure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Compactness of the energy ball in the uniform topology, using
Banach–Alaoglu on the closed dual ball and the Riesz representation.
Rayleigh maxima for continuous densities are attained and continuous. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace Topology

namespace Spectral
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace X] (K : X → H)

def energyBall : Set C(X, ℝ) :=
  {v | ∃ u : H, ‖u‖ ≤ 1 ∧ ∀ x, v x = ⟪u,K x⟫_ℝ}

theorem ball_nonempty : (energyBall K).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

theorem ball_compact [CompleteSpace H] (hK : Continuous K) :
    IsCompact (energyBall K) := by
  let D : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) 1
  have hD : IsCompact D := WeakDual.isCompact_closedBall ℝ _ _
  have hb (l : D) : ‖WeakDual.toStrongDual l.val‖ ≤ 1 := by
    simpa only [D,mem_preimage,mem_closedBall,dist_zero_right] using l.property
  let g : D × X → ℝ := fun p => p.1.val (K p.2)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h₁ : Continuous (fun z : D × X => z.1.val (K p.2)) :=
      (WeakDual.eval_continuous (𝕜 := ℝ) (K p.2)).comp
        (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous (fun z : D × X => K z.2) := hK.comp continuous_snd
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (h₁.tendsto p) (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp (h₂.tendsto p) (ε/2) (half_pos hε)] with z hz hy
    have t := (WeakDual.toStrongDual z.1.val).le_opNorm (K z.2 - K p.2)
    rw [map_sub] at t
    have e : dist (g z) (z.1.val (K p.2)) ≤ dist (K z.2) (K p.2) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact t.trans (mul_le_of_le_one_left (norm_nonneg _) (hb z.1))
    exact (dist_triangle (g z) (z.1.val (K p.2)) (g p)).trans_lt
      (by simpa only [add_halves] using add_lt_add (e.trans_lt hy) hz)
  let F : C(D, C(X, ℝ)) := (⟨g,hg⟩ : C(D × X, ℝ)).curry
  have eq : energyBall K = range F := by
    ext v
    constructor
    · rintro ⟨u,hu,he⟩
      let l := InnerProductSpace.toDual ℝ H u
      have hl : StrongDual.toWeakDual l ∈ D := by
        change dist l 0 ≤ 1
        simpa [l] using hu
      refine ⟨⟨_,hl⟩,?_⟩
      ext x
      exact (he x).symm
    · rintro ⟨l,rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual l.val), ?_, ?_⟩
      · rw [LinearIsometryEquiv.norm_map]
        exact hb l
      · intro x
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  rw [eq]
  exact isCompact_range F.continuous

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

def moment (W v : C(X, ℝ)) : ℝ := ∫ x, W x * (v x)^2 ∂μ

theorem continuous_moment : Continuous (fun p : C(X, ℝ) × C(X, ℝ) => moment μ p.1 p.2) := by
  let T : C(X, ℝ) →L[ℝ] Lp ℝ 1 μ := ContinuousMap.toLp 1 μ ℝ
  have h : Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂μ) := by
    have hT := (continuous_integral (μ := μ) (G := ℝ)).comp T.continuous
    refine hT.congr (fun f => ?_)
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)
  exact h.comp (continuous_fst.mul (continuous_snd.pow 2))

def level (W : C(X, ℝ)) := sSup (moment μ W '' energyBall K)

variable [CompleteSpace H]

theorem level_continuous (hK : Continuous K) : Continuous (level K μ) := by
  exact (ball_compact K hK).continuous_sSup (f := moment μ) (continuous_moment μ)

theorem level_greatest (hK : Continuous K) (W : C(X, ℝ)) :
    IsGreatest (moment μ W '' energyBall K) (level K μ W) := by
  have h : Continuous (moment μ W) := (continuous_moment μ).comp
    (continuous_const.prodMk continuous_id)
  have hc := (ball_compact K hK).image h
  exact ⟨hc.sSup_mem ((ball_nonempty K).image _), fun _ hb => le_csSup hc.bddAbove hb⟩

def test (W : C(X, ℝ)) (u : H) := ∫ x, W x * ⟪u,K x⟫_ℝ^2 ∂μ

theorem level_attained (hK : Continuous K) (W : C(X, ℝ)) :
    ∃ u : H, ‖u‖ ≤ 1 ∧ test K μ W u = level K μ W := by
  obtain ⟨v,⟨u,hu,he⟩,eq⟩ := (level_greatest K μ hK W).1
  refine ⟨u,hu,?_⟩
  simpa only [moment,he,test] using eq

theorem test_le_level (hK : Continuous K) (W : C(X, ℝ)) (u : H) :
    test K μ W u ≤ level K μ W * ⟪u,u⟫_ℝ := by
  by_cases h : u = 0
  · simp [h,test]
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ ≤ 1 := by simp [v,norm_smul,h]
  let f : C(X, ℝ) := ⟨fun x => ⟪v,K x⟫_ℝ, continuous_const.inner hK⟩
  have le : test K μ W v ≤ level K μ W :=
    (level_greatest K μ hK W).2 ⟨f,⟨v,hv,fun _ => rfl⟩,rfl⟩
  calc
    test K μ W u = test K μ W v * ⟪u,u⟫_ℝ := by
      rw [test, test, ← integral_mul_const, real_inner_self_eq_norm_sq]
      apply integral_congr_ae
      filter_upwards with x
      simp only [v,real_inner_smul_left]
      have hu := norm_ne_zero_iff.mpr h
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right le real_inner_self_nonneg

theorem dominant_of_level (hK : Continuous K) (W : C(X, ℝ)) (h : level K μ W = 1) :
    dominant (test K μ W) := by
  have ub (u : H) : test K μ W u ≤ ⟪u,u⟫_ℝ := by simpa [h] using test_le_level K μ hK W u
  obtain ⟨u,hu,e⟩ := level_attained K μ hK W
  rw [h] at e
  refine ⟨ub,u,?_,le_antisymm ?_ (ub u)⟩
  · intro he
    simp [he,test] at e
  · rw [real_inner_self_eq_norm_sq, e]
    nlinarith [norm_nonneg u]

end Spectral
