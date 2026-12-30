import Spectral.RobinFront

/-! Strict local and global comparisons for the first Robin gap. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Spectral.RobinCorner

/-- A trial curve at the right endpoint of a cell bounds all gaps
in the cell. L is the lower bound on the scaled contact integral. -/
theorem exclude_cell {A t M r l L g : ℝ}
    (ha : 0 < A) (hl : 1 < l) (ht : l ≤ t) (hm : 0 < M+r)
    (trial : L ≤ A*(M+r)) (test : g < (l-1)*(L/(M+r))) :
    g < (t-1)*A := by
  have h := (div_le_iff₀ hm).mpr trial
  exact (test.trans_le (mul_le_mul_of_nonneg_left h (sub_pos.mpr hl).le)).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht 1) ha.le)

/-- The divided Taylor polynomial has an arbitrary finite list
of higher terms. The last term may use a derivative at an
unspecified intermediate point. -/
theorem quadratic_bound {ι : Type*} (S : Finset ι) (c : ι → ℝ) (k : ι → ℕ)
    {r h A Q g d : ℝ} (hr : |h| ≤ r)
    (rep : Q = g+h^2*(A + ∑ i ∈ S, c i*h^(k i)))
    (margin : d ≤ A - ∑ i ∈ S, |c i| * r^(k i)) :
    g+d*h^2 ≤ Q := by
  have e : ∑ i ∈ S, -(|c i| * r^(k i)) ≤ ∑ i ∈ S, c i*h^(k i) := by
    apply Finset.sum_le_sum
    intro i _
    apply le_trans _ (neg_abs_le (c i*h^(k i)))
    rw [abs_mul,abs_pow]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hr _) (abs_nonneg _))
  rw [Finset.sum_neg_distrib] at e
  rw [rep,mul_comm d]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
  linarith only [margin,e]

/-- Equality identifies the two ratios once the remaining cells
are excluded and both local bounds have a positive quadratic term. -/
theorem only_two {x a b r s g d e G : ℝ} (hd : 0 < d) (he : 0 < e)
    (nearA : |x-a| ≤ r → g+d*(x-a)^2 ≤ G)
    (nearB : |x-b| ≤ s → g+e*(x-b)^2 ≤ G)
    (outside : r < |x-a| → s < |x-b| → g < G) (minimizes : G ≤ g) :
    x=a ∨ x=b := by
  rcases le_or_gt |x-a| r with h|h
  · left
    by_contra hne
    linarith only [nearA h,minimizes,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  rcases le_or_gt |x-b| s with p|p
  · right
    by_contra hne
    linarith only [nearB p,minimizes,mul_pos he (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  exact False.elim ((outside h p).not_ge minimizes)

theorem contact_slopes {g M N r : ℝ} (hg : 0 < g) (hm : 0 < M+r) (h : M < N) :
    -g/(M+r) < -g/(N+r) := by
  have hn : 0 < N+r := by linarith
  rw [div_lt_div_iff₀ hm hn]
  linarith only [mul_lt_mul_of_pos_left h hg]

/-- When two equal values have distinct derivatives, the branch
with larger derivative wins to the left and the other to the right. -/
theorem sides {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : f x=g x) (hab : a < b) :
    (∀ᶠ t in 𝓝[<] x, g t < f t) ∧ (∀ᶠ t in 𝓝[>] x, f t < g t) := by
  have lt : ∀ᶠ t in 𝓝[≠] x, slope f x t < slope g x t :=
    (hasDerivAt_iff_tendsto_slope.mp hf).eventually_lt
      (hasDerivAt_iff_tendsto_slope.mp hg) hab
  constructor
  · filter_upwards [lt.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin]
      with t ht (hx : t < x)
    rw [slope_def_field,slope_def_field,h,div_lt_iff_of_neg (sub_neg.mpr hx),
      div_mul_cancel₀ _ (sub_neg.mpr hx).ne] at ht
    linarith
  · filter_upwards [lt.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin]
      with t ht (hx : x < t)
    rw [slope_def_field,slope_def_field,h,div_lt_div_iff_of_pos_right (sub_pos.mpr hx)] at ht
    linarith

/-- The optimal value has the indicated one-sided slopes and
has no derivative at the crossing. The lower envelope only
needs to agree with the value in a neighborhood of the crossing. -/
theorem corner {f g F : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) (h : f x=g x) (hab : a < b)
    (loc : ∀ᶠ t in 𝓝 x, F t = min (f t) (g t)) :
    Tendsto (slope F x) (𝓝[<] x) (𝓝 b) ∧
      Tendsto (slope F x) (𝓝[>] x) (𝓝 a) ∧ ¬ DifferentiableAt ℝ F x := by
  obtain ⟨l,r⟩ := sides hf hg h hab
  have eq : F x = g x := by rw [loc.self_of_nhds,h,min_self]
  have left : Tendsto (slope F x) (𝓝[<] x) (𝓝 b) := by
    apply ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE _)).congr'
    filter_upwards [l,loc.filter_mono nhdsWithin_le_nhds] with t ht hF
    rw [slope_def_field,slope_def_field,eq,hF,min_eq_right ht.le]
  have right : Tendsto (slope F x) (𝓝[>] x) (𝓝 a) := by
    apply ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE _)).congr'
    filter_upwards [r,loc.filter_mono nhdsWithin_le_nhds] with t ht hF
    rw [slope_def_field,slope_def_field,eq,h,hF,min_eq_left ht.le]
  refine ⟨left,right,fun d => ?_⟩
  have hd := hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt
  have h1 := tendsto_nhds_unique left (hd.mono_left (nhdsLT_le_nhdsNE _))
  have h2 := tendsto_nhds_unique right (hd.mono_left (nhdsGT_le_nhdsNE _))
  exact hab.ne (h2.trans h1.symm)

/-- Equating the two derivatives along a curve of equal stationary
values gives the change in crossing mass per unit boundary change.
The constants l and h are M + ρ on the two branches. -/
theorem boundary_shift {g l h u v x : ℝ} (hg : 0 < g)
    (hl : 0 < l) (hh : l < h)
    (equal : g/l*(u-x) = g/h*(v-x)) :
    x = (h*u-l*v)/(h-l) := by
  have hp := hl.trans hh
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hl.ne' hp.ne'] at equal
  rw [eq_div_iff (sub_pos.mpr hh).ne']
  apply mul_left_cancel₀ hg.ne'
  linarith only [equal]

/-- Propagation down the free exterior multiplies the squared
trace difference by the squared attenuation. -/
theorem boundary_trace {a e b J Z v : ℝ}
    (hb : a^2 < b^2) (tail : (e^2-a^2)*Z=J)
    (free : (b^2-a^2)*v^2=e^2-a^2) :
    Z*v^2 = J/(b^2-a^2) := by
  rw [eq_div_iff (sub_pos.mpr hb).ne', ←tail, ←free]
  ring

end Spectral.RobinCorner
