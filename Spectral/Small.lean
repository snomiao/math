import Spectral.Step

/-! Comparisons for the small-background problem. The analytic
inputs are the reparametrization of the profiles, bounds for
the inverse power, and the limiting quadratures. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Spectral.Small

/-- The two cost deficits have the favorable sign after
subtracting the two level equations. -/
theorem defect {A a B b c M U H G E N comparison : ℝ}
    (levels : B-b = c*(A-a)) (mode : H = b*M)
    (ground : a*U ≤ G) (square : E ≤ H-G-comparison)
    (budget : B*M-A*U-comparison+N ≤ 0) :
    E+N ≤ |A-a| * |c*M-U| := by
  rw [← abs_mul]
  apply le_trans _ (neg_le_abs _)
  linarith only [mode,ground,square,budget,congrArg (· * M) levels]

/-- A pointwise form of the weighted comparison used after matching
the heights. Only the integrals of b and c enter the final bound. -/
theorem weighted_square {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2 ≤ b*c) (t : ℝ) : 2*t*a ≤ t^2*b+c := by
  have hsq : (2*t*a)^2 ≤ (t^2*b+c)^2 := by
    linarith only [sq_nonneg (t^2*b-c),mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  have nonneg : 0 ≤ t^2*b+c := by positivity
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) nonneg).mp
    (by rwa [sq_abs]))

theorem weighted_integral {a b c : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (ia : IntervalIntegrable a volume 0 1)
    (ib : IntervalIntegrable b volume 0 1)
    (ic : IntervalIntegrable c volume 0 1)
    (h : ∀ x ∈ Icc 0 1, 0 ≤ b x ∧ 0 ≤ c x ∧ a x^2 ≤ b x*c x)
    (bound : (∫ t in (0:ℝ)..1, b t) ≤ K) :
    (∫ t in (0:ℝ)..1, a t)^2 ≤ K*(∫ t in (0:ℝ)..1, c t) := by
  let u := (∫ t in (0:ℝ)..1, a t)/K
  have le := intervalIntegral.integral_mono_on zero_le_one
    (ia.const_mul (2*u)) ((ib.const_mul (u^2)).add ic)
    (fun x hx => weighted_square (h x hx).1 (h x hx).2.1 (h x hx).2.2 u)
  simp only [intervalIntegral.integral_add (ib.const_mul (u^2)) ic,
    intervalIntegral.integral_const_mul] at le
  have key : 2*u*(∫ t in (0:ℝ)..1, a t) ≤ u^2*K+(∫ t in (0:ℝ)..1, c t) :=
    le.trans (add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg u)) le_rfl)
  unfold u at key
  field_simp at key
  linarith only [key]

/-- A common final step for fixed mean and for a varying mean with
an unbounded, but controlled, inverse-power integral. Here e is
the square root of the speed deficit. -/
theorem uniqueness {d e N M k : ℝ} (hn : 0 ≤ N)
    (hk : 0 ≤ k) (small : k*(2*M+1) < 1)
    (dist : d^2 ≤ M*(e^2+N))
    (deficit : e^2+N ≤ k*d*(d+e)) : d = 0 := by
  have nonneg : 0 ≤ e^2+N := by positivity
  have upper : d*(d+e) ≤ (2*M+1)*(e^2+N) := by
    linarith only [dist,hn,sq_nonneg (d-e),sq_nonneg d,sq_nonneg e]
  have endpt : e^2+N ≤ k*(2*M+1)*(e^2+N) := by
    linarith only [deficit,mul_le_mul_of_nonneg_left upper hk]
  have zero := nonneg.eq_of_not_lt (fun pos =>
    endpt.not_gt (mul_lt_of_lt_one_left pos small))
  rw [← zero,mul_zero] at dist
  exact sq_eq_zero_iff.mp (le_antisymm dist (sq_nonneg d))

/-- Strict chord comparison at two common endpoints, applied to
the two integral functions representing the beta quotient. -/
theorem chord {f g : ℝ → ℝ} {r : ℝ}
    (hf : StrictConvexOn ℝ (Icc (0:ℝ) (1/2)) f)
    (hg : StrictConcaveOn ℝ (Icc (0:ℝ) (1/2)) g)
    (ha : f 0 = g 0) (hb : f (1/2) = g (1/2))
    (hl : 0 < r) (hr : r < 1/2) : f r < g r := by
  have e : (0:ℝ) < 1/2 := by norm_num
  have l := left_mem_Icc.mpr e.le
  have u := right_mem_Icc.mpr e.le
  have s : 0 < 1-2*r := by linarith
  have t : 0 < 2*r := by positivity
  have eq : 1-2*r+2*r = 1 := by ring
  have c := hf.2 l u e.ne s t eq
  have d := hg.2 l u e.ne s t eq
  simp only [smul_eq_mul,ha,hb] at c d
  have id : (1-2*r)*0+2*r*(1/2) = r := by ring
  rw [id] at c d
  exact c.trans d

theorem endpoint {ν m : ℝ} (hn : 0 < ν) (hm : 0 < m)
    (h : m < 1/(ν+1)) :
    1-ν/(ν+1) < 1/m-ν/(ν+1)*(ν+2) := by
  have hp : 0 < ν+1 := by positivity
  have lt := (lt_div_iff₀ hp).mp h
  field_simp
  linarith only [mul_lt_mul_of_pos_right lt hp]

/-- Pull the limiting probability law back by its increasing
quantile. If a centered function changes sign once, its integral
against a strictly decreasing function has a strict sign. -/
theorem covariance {F J : ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo 0 1)
    (cf : ContinuousOn F (Icc 0 1)) (cj : ContinuousOn J (Icc 0 1))
    (sign : ∀ t ∈ Icc 0 1, (t < c → F t < 0) ∧ (c < t → 0 < F t))
    (center : (∫ t in (0:ℝ)..1, F t) = 0)
    (dec : StrictAntiOn J (Icc 0 1)) :
    (∫ t in (0:ℝ)..1, J t*F t) < 0 := by
  have mem := Ioo_subset_Icc_self hc
  have h : (∫ t in (0:ℝ)..1, J t*F t) < (∫ t in (0:ℝ)..1, J c*F t) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (cj.mul cf) (continuousOn_const.mul cf)
    · intro t ht
      have h := Ioc_subset_Icc_self ht
      rcases lt_trichotomy t c with lt|e|gt
      · exact (mul_lt_mul_of_neg_right (dec h mem lt) ((sign t h).1 lt)).le
      · rw [e]
      · exact (mul_lt_mul_of_pos_right (dec mem h gt) ((sign t h).2 gt)).le
    · have h := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
      exact ⟨0,h,mul_lt_mul_of_neg_right (dec h mem hc.1) ((sign 0 h).1 hc.1)⟩
  rw [intervalIntegral.integral_const_mul,center,mul_zero] at h
  exact h

/-- The coefficient for the ratio contains the direct shape
contribution and a second negative covariance. -/
theorem order {ν s g r d G R : ℝ} (hs : 0 < s) (hn : 0 < ν)
    (hd : 0 < d) (hg : G < 0) (hr : R < G)
    (gap : g/s = -G/2) (ratio : r/s = ν*d-R/2) :
    0 < g ∧ g < r := by
  constructor
  · apply (div_pos_iff_of_pos_right hs).mp
    rw [gap]
    linarith only [hg]
  · apply (div_lt_div_iff_of_pos_right hs).mp
    rw [gap,ratio]
    linarith only [hr,mul_pos hn hd]

end Spectral.Small
