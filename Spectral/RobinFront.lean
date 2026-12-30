import Spectral.RobinPair
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic

/-! First-level derivatives from two-sided comparisons. -/

noncomputable section
open Filter
open scoped Topology
namespace Spectral.RobinFront

/-- The support estimate with competitors in either order gives
the derivative whenever the two coefficients have the same limit. -/
theorem envelope {f g h : ℝ → ℝ} {x d : ℝ}
    (low : ∀ᶠ y in 𝓝[≠] x, (y-x)*g y ≤ f y-f x)
    (up : ∀ᶠ y in 𝓝[≠] x, f y-f x ≤ (y-x)*h y)
    (lg : Tendsto g (𝓝[≠] x) (𝓝 d)) (lh : Tendsto h (𝓝[≠] x) (𝓝 d)) :
    HasDerivAt f d x := by
  have limits : ∀ᶠ y in 𝓝[≠] x, min (g y) (h y) ≤ slope f x y ∧
      slope f x y ≤ max (g y) (h y) := by
    filter_upwards [low,up,self_mem_nhdsWithin] with y a b ne
    change y ≠ x at ne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne ne with hn|hp
    · have l := sub_neg.mpr hn
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg l).mpr
        (by rwa [mul_comm])), ((div_le_iff_of_neg l).mpr
        (by rw [mul_comm]; exact a)).trans (le_max_left _ _)⟩
    · have l := sub_pos.mpr hp
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ l).mpr
        (by rw [mul_comm]; exact a)), ((div_le_iff₀ l).mpr
        (by rw [mul_comm]; exact b)).trans (le_max_right _ _)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have g1 := lg.min lh
  have g2 := lg.max lh
  rw [min_self] at g1
  rw [max_self] at g2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g1 g2
    (limits.mono fun _ h => h.1) (limits.mono fun _ h => h.2)

/-- Changing only the ceiling. m and k are the energy coefficients
of the rescaled nodal tests divided by the competing ratio. -/
theorem ceiling {f m k b : ℝ → ℝ} {x s : ℝ}
    (pos : ∀ᶠ y in 𝓝 x, 0 < b y)
    (lower : ∀ᶠ y in 𝓝 x, b x*f x+(x-y)*m y ≤ b x*f y)
    (upper : ∀ᶠ y in 𝓝 x, b y*f y+(y-x)*k y ≤ b y*f x)
    (lb : ContinuousAt b x) (lm : Tendsto m (𝓝[≠] x) (𝓝 s))
    (lk : Tendsto k (𝓝[≠] x) (𝓝 s)) :
    HasDerivAt f (-s/b x) x := by
  have p : 0 < b x := pos.self_of_nhds
  apply envelope (g := fun y => -m y/b x) (h := fun y => -k y/b y)
  · filter_upwards [lower.filter_mono nhdsWithin_le_nhds] with y h
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith
  · filter_upwards [upper.filter_mono nhdsWithin_le_nhds,
        pos.filter_mono nhdsWithin_le_nhds] with y h hpos
    rw [← mul_div_assoc,le_div_iff₀ hpos]
    linarith
  · exact lm.neg.div tendsto_const_nhds p.ne'
  · exact lk.neg.div lb.continuousWithinAt p.ne'

/-- Changing only the mass ratio. -/
theorem mass {f M : ℝ → ℝ} {x : ℝ}
    (pos : ∀ᶠ y in 𝓝 x, 0 < M y+y ∧ 0 < M x+y ∧ 0 < M y+x)
    (lower : ∀ᶠ y in 𝓝 x, (M x+x)*f x ≤ (M x+y)*f y)
    (upper : ∀ᶠ y in 𝓝 x, (M y+y)*f y ≤ (M y+x)*f x)
    (lf : ContinuousAt f x) (lM : ContinuousAt M x) :
    HasDerivAt f (-f x/(M x+x)) x := by
  have hp := pos.self_of_nhds.1
  apply envelope (g := fun y => -f x/(M x+y)) (h := fun y => -f y/(M y+x))
  · filter_upwards [lower.filter_mono nhdsWithin_le_nhds,
        pos.filter_mono nhdsWithin_le_nhds] with y h hy
    rw [← mul_div_assoc,div_le_iff₀ hy.2.1]
    linarith
  · filter_upwards [upper.filter_mono nhdsWithin_le_nhds,
        pos.filter_mono nhdsWithin_le_nhds] with y h hy
    rw [← mul_div_assoc,le_div_iff₀ hy.2.2]
    linarith
  · exact tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) hp.ne'
  · exact lf.continuousWithinAt.neg.div
      (lM.continuousWithinAt.add tendsto_const_nhds) hp.ne'

/-- At a fixed ceiling, reciprocal first level is strictly below
the supporting line at every different mass balance. -/
theorem tangent {A B M r s : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hm : 0 < M+r) (support : (M+r)*A < (M+s)*B) :
    1/B < 1/A+(s-r)/((M+r)*A) := by
  field_simp
  linarith only [support]

theorem strict_chord {x y z u v w h t : ℝ}
    (ht : 0 < t) (ht' : t < 1)
    (hz : z = (1-t)*x+t*y)
    (l : u < w+(x-z)*h) (r : v < w+(y-z)*h) :
    (1-t)*u+t*v < w := by
  linarith only [mul_lt_mul_of_pos_left l (sub_pos.mpr ht'),
    mul_lt_mul_of_pos_left r ht,congrArg (fun a => a*h) hz]

/-- As the permitted negative mass increases, the upper contact
value M strictly increases at a fixed ratio ceiling. -/
theorem contact_increases {x y a b M N : ℝ} (h : x < y)
    (ha : 0 < a) (hM : 0 < M+x) (hN : 0 < N+y)
    (l : (M+x)*a < (M+y)*b) (r : (N+y)*b < (N+x)*a) :
    M < N := by
  have h1 : 0 < M+y := by linarith
  apply lt_of_mul_lt_mul_left _ (mul_pos ha (sub_pos.mpr h)).le
  linarith only [mul_lt_mul_of_pos_left l hN, mul_lt_mul_of_pos_left r h1]

theorem gap_derivatives {A : ℝ → ℝ} {T u v c : ℝ}
    (hc : 0 < c) (d : HasDerivAt A (-v/c) T) (moment : c*A T = T*v-u) :
    HasDerivAt (fun t => t*A t) (-u/c) T ∧
      HasDerivAt (fun t => (t-1)*A t) ((v-u)/c) T := by
  constructor
  · convert (hasDerivAt_id' T).mul d using 1
    field_simp
    linarith only [moment]
  · convert ((hasDerivAt_id' T).sub_const 1).mul d using 1
    field_simp
    linarith only [moment]

end Spectral.RobinFront
