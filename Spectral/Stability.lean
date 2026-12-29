import Spectral.Measure

/-! Deficit control for a coupling of the two probability measures.
The probability space can be the product of the two Jordan factors. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem point_deficit (u x y : H) {g P N d : ℝ} (hg : 0 < g)
    (hp : 0 < P) (hn : 0 < N) (hu : ⟪u,u⟫_ℝ = 1)
    (hx : ⟪x,x⟫_ℝ = g) (hy : ⟪y,y⟫_ℝ = g)
    (hd : 0 ≤ d) (hxy : d ≤ ⟪x,y⟫_ℝ) (hs : 1 ≤ score g d P N) :
    (P*N) * (⟪x,y⟫_ℝ^2-d^2) ≤
    (1+N*g) * (score g d P N - pair x y P N u) := by
  have e := mul_le_mul_of_nonneg_left
    (evaluation_bound u x y N g _ hx hy rfl hg hn.le) hp.le
  rw [hu] at e
  have low : 0 ≤ ⟪x,y⟫_ℝ^2-d^2 := by nlinarith
  have cs := real_inner_mul_inner_self_le u y
  rw [hu, hy] at cs
  have cmp : 0 ≤ g - ⟪u,y⟫_ℝ^2 := by nlinarith
  have extra := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hn.le) cmp
  have rest := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.le hn.le)
    low) hn.le) (sq_nonneg ⟪u,y⟫_ℝ)
  unfold score at extra ⊢
  unfold pair
  linarith only [e, extra, rest]

theorem coupling_deficit {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (u : H) (x y : Z → H) (hxc : Continuous x) (hyc : Continuous y)
    {g P N d : ℝ} (hg : 0 < g) (hp : 0 < P) (hn : 0 < N) (hu : ⟪u,u⟫_ℝ = 1)
    (hx : ∀ z, ⟪x z,x z⟫_ℝ = g) (hy : ∀ z, ⟪y z,y z⟫_ℝ = g)
    (hd : 0 ≤ d) (hxy : ∀ z, d ≤ ⟪x z,y z⟫_ℝ) (hs : 1 ≤ score g d P N)
    (level : (∫ z, pair (x z) (y z) P N u ∂μ) = 1) :
    (P*N) * (∫ z, (⟪x z,y z⟫_ℝ^2-d^2) ∂μ) ≤
    (1+N*g) * (score g d P N - 1) := by
  have int {f : Z → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hc : Continuous (fun z => pair (x z) (y z) P N u) :=
    (continuous_const.mul ((continuous_const.inner hxc).pow 2)).sub
      (continuous_const.mul ((continuous_const.inner hyc).pow 2))
  have h := integral_mono
    (int (continuous_const.mul (((hxc.inner hyc).pow 2).sub continuous_const)))
    (int (continuous_const.mul (continuous_const.sub hc)))
    (fun z => point_deficit u (x z) (y z) hg hp hn hu (hx z) (hy z) hd (hxy z) hs)
  rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _) (int hc),
    level] at h
  simpa using h

end Spectral
