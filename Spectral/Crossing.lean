import Spectral.Pruefer
import Mathlib.Analysis.Calculus.DerivativeTest

/-! Uniqueness of the gap minimum in the two-mass cell problem.
The comparison of variations and the final scalar uniqueness test
are separated from the matching ODE and its differentiability. -/
noncomputable section
open MeasureTheory Set Filter Topology SignType
namespace Spectral.Crossing

/-- Convert the equality of the two weighted integrals to the
strict free-stretch condition. Here r is K⁻¹. -/
theorem free_contact {s X D K r b η : ℝ}
    (hx : 0 < X) (hd : X < D) (hk : 1 < K)
    (hr : K*r = 1) (hb : 0 < b) (hs : X^2 < 1)
    (hη : η = (K^2-1)*(1-X^2))
    (geom : 1-X^2 = X*D*(K+r)*b+(1+s+X^2)*b^2)
    (mass : 2*X*D*K*b < (η-s-2*X^2)*b^2) :
    1 < K*b ∧ X < D*K*b := by
  have pd := hx.trans hd
  have pk : 0 < K := by linarith
  have kr : r < K := by
    apply lt_of_mul_lt_mul_left _ pk.le
    nlinarith only [hr,hk]
  have gap : 0 < X*D*(K-r)*b := by
    have : 0 < K-r := sub_pos.mpr kr
    positivity
  have le : 1 < (K*b)^2 := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hs.le)
    linarith only [geom,mass,gap,congrArg (· * b^2) hη]
  have lt : 1 < K*b := by
    nlinarith only [le,mul_pos pk hb]
  exact ⟨lt,hd.trans (by rw [mul_assoc]; exact lt_mul_of_one_lt_right pd lt)⟩

theorem small_cut {s X D K r b : ℝ} (hx : 0 < X) (hd : 0 < D) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (h : X < D*K*b)
    (geom : 1-X^2 = X*D*(K+r)*b+(1+s+X^2)*b^2) :
    X^2 < 1/2 ∧ X^2+X*D*b*r < 1-X^2 := by
  have hr' : 0 < X*D*b*r := by positivity
  have hp : 0 < (1+s+X^2)*b^2 := by positivity
  constructor <;> linarith only [geom,hr',hp,mul_lt_mul_of_pos_left h hx]

theorem ground_growth {X D K b E : ℝ} (hx : 0 < X) (hb : 0 < b)
    (hb' : b < 1) (h : 1 < K*b) (hk : X < D*K*b)
    (energy : E*(1-b^2) = (D^2+K^2*X^2)*b^2+2*X*D*K*b) :
    3*X^2 < E := by
  have b1 : 0 < 1-b^2 := by nlinarith
  apply lt_of_mul_lt_mul_right _ b1.le
  have k : 1 < (K*b)^2 := by nlinarith
  linarith only [energy,mul_lt_mul_of_pos_left hk hx,
    mul_lt_mul_of_pos_right k (sq_pos_of_pos hx),sq_nonneg (D*b),sq_nonneg (X*b)]

/-- The sharp local bound used in the contradiction H ≤ 1.
The sum of squares in the proof stays positive even at the endpoints. -/
theorem scalar {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (1-r^2)*(2+2*(r^2+r)/(1-r^2/2)) < 3 := by
  have d : 0 < 1-r^2/2 := by nlinarith
  have p : 0 < (1-r-r^2)^2+r^2/2 := by
    rcases hr.eq_or_lt with h|h
    · rw [← h]; norm_num
    · positivity
  apply lt_of_mul_lt_mul_right _ d.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ d.ne']
  linarith only [p]

theorem pointwise {r t H v : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (ht : t^2 ≤ r^2/2) (hh : H ≤ 1) (hv : 2*t*v ≤ r^2+r) :
    (1-r^2)*(1+H+4*t*v/(1-t^2)) < 3 := by
  refine lt_of_le_of_lt ?_ (scalar hr hu)
  apply mul_le_mul_of_nonneg_left _ (by nlinarith)
  refine add_le_add (by linarith only [hh]) ?_
  have p : 0 < 1-r^2/2 := by nlinarith
  calc
    _ ≤ 2*(r^2+r)/(1-t^2) :=
           div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) p (by linarith)


/-- Integrate the pointwise inequality. The hypotheses encode the
moving-cut cancellation and the bound obtained by differentiating
the central length at fixed spatial coordinate. -/
theorem parameter_growth {L X H : ℝ} {V t v : ℝ → ℝ} (hl : 0 ≤ L)
    (hv : ∀ x ∈ Icc 0 L, 0 ≤ V x)
    (hi : IntervalIntegrable V volume 0 L)
    (geometry : ∀ x ∈ Icc 0 L, 0 ≤ t x ∧ t x ≤ X ∧ (t x)^2 ≤ (t x/X)^2/2)
    (hx : 0 < X)
    (velocity : H ≤ 1 → ∀ x ∈ Icc 0 L, 2*t x*v x ≤ (t x/X)^2+t x/X)
    (integrable : IntervalIntegrable (fun x => (X^2-(t x)^2)*
      (1+H+4*t x*v x/(1-(t x)^2))*V x) volume 0 L)
    (variation : 3*X^2*(∫ x in 0..L, V x) <
      ∫ x in 0..L, (X^2-(t x)^2)*(1+H+4*t x*v x/(1-(t x)^2))*V x) :
    1 < H := by
  by_contra! hh
  apply variation.not_ge
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hl integrable (hi.const_mul _) ?_
  intro x h
  obtain ⟨ht,le,sq⟩ := geometry x h
  have hu := (div_le_one hx).mpr le
  have r := pointwise (div_nonneg ht hx.le) hu sq hh (velocity hh x h)
  have eq : X^2*(1-(t x/X)^2) = X^2-(t x)^2 := by field_simp
  apply mul_le_mul_of_nonneg_right _ (hv x h)
  rw [← eq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left r.le (sq_nonneg X)).trans_eq (mul_comm _ _)

/-- Lower bound on the relative speed of the cut from differentiating
the mass constraint and bounding the central density ratio. -/
theorem cut_rate {Q H B X f : ℝ} (hh : 1 < H) (hx : 0 < X) (hf : 0 < f)
    (hs : X^2 < 1/2) (hm : (1-X^2)^2*X*f ≤ B)
    (hd : (1+H)*B/2 < Q*X*f) : 1/4 < Q := by
  have le : 1/4 < (1-X^2)^2 := by
    nlinarith only [hs,sq_nonneg (1/2-X^2)]
  have hb := lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right le hx) hf) hm
  have bp : 0 < B := lt_trans (by positivity) hb
  apply lt_of_mul_lt_mul_right _ (mul_pos hx hf).le
  linarith only [hb,hd,mul_lt_mul_of_pos_right hh bp]

/-- After division by η sinh² d the sum of the two potentially
competing terms has strictly negative derivative. -/
theorem crossing {I J Q dI dJ R : ℝ} (hi : 0 < I)
    (hj : I < J/2) (hq : 1/4 < Q) (ha : dI ≤ (1-2*Q)*I)
    (hb : dJ < -Q*J) (hr : R ≤ 0) : R+dI+dJ < 0 := by
  have jp : 0 < J := by linarith
  linarith only [hj,ha,hb,hr,mul_lt_mul_of_pos_right hq hi,
    mul_lt_mul_of_pos_right hq jp]

/-- Derivative of the first-root gap with its positive constant omitted. -/
theorem gap_deriv {A : ℝ → ℝ} {x ρ M u y : ℝ} (hp : 0 < M+ρ)
    (ha : HasDerivAt A (-y/(M+ρ)) x)
    (hm : x*y-u = A x*(M+ρ)) :
    HasDerivAt (fun t => (t-1)*A t) ((y-u)/(M+ρ)) x := by
  convert ((hasDerivAt_id' x).sub_const (1:ℝ)).mul ha using 1
  field_simp
  linarith only [hm]

/-- A continuous function whose zeros all have positive derivative
cannot go from a nonnegative to a nonpositive value. -/
theorem no_return {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (start : 0 ≤ f a) (finish : f b ≤ 0)
    (hz : ∀ z ∈ Icc a b, f z = 0 → 0 < deriv f z) : False := by
  have left : ∀ᶠ x in 𝓝[>] a, 0 < f x := by
    rcases start.eq_or_lt with h|h
    · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
        (hz a (left_mem_Icc.mpr hab.le) h.symm) h.symm
      filter_upwards [nhdsWithin_le_nhds hs,self_mem_nhdsWithin]
        with x eq (lt : a < x)
      exact sign_eq_one_iff.mp (eq.trans (sign_pos (sub_pos.mpr lt)))
    · have ha : ContinuousWithinAt f (Ioi a) a := by
        apply (hc a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hab),
          self_mem_nhdsWithin] with x xb (xa : a < x)
        exact ⟨xa.le,xb.le⟩
      exact ha.eventually (eventually_gt_nhds h)
  have inside : ∀ᶠ p in 𝓝[>] a, a < p ∧ p < b := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (eventually_lt_nhds hab)] with p h k using ⟨h,k⟩
  obtain ⟨p,hp,pa,pb⟩ := (left.and inside).exists
  have sub : Icc p b ⊆ Icc a b := Icc_subset_Icc_left pa.le
  have closed := (hc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := (0:ℝ)))
  obtain ⟨z,hz'⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isLeast
    ⟨b,right_mem_Icc.mpr pb.le,finish⟩
  obtain ⟨mem,val⟩ := hz'.1
  change f z ≤ 0 at val
  have pz : p < z := mem.1.lt_of_ne (by intro e; rw [← e] at val; exact hp.not_ge val)
  have right : ∀ᶠ x in 𝓝[<] z, f x < 0 := by
    rcases val.eq_or_lt with h|h
    · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (hz z (sub mem) h) h
      filter_upwards [nhdsWithin_le_nhds hs,self_mem_nhdsWithin]
        with x eq (lt : x < z)
      exact sign_eq_neg_one_iff.mp (eq.trans (sign_neg (sub_neg.mpr lt)))
    · have hz0 : ContinuousWithinAt f (Iio z) z := by
        apply (hc z (sub mem)).mono_of_mem_nhdsWithin
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (pa.trans pz)),
          self_mem_nhdsWithin] with x ax (lt : x < z)
        exact ⟨ax.le,lt.le.trans mem.2⟩
      exact hz0.eventually (eventually_lt_nhds h)
  have inside' : ∀ᶠ x in 𝓝[<] z, x < z ∧ p < x := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (eventually_gt_nhds pz)] with x h k using ⟨h,k⟩
  obtain ⟨x,hx,xz,px⟩ := (right.and inside').exists
  exact xz.not_ge (hz'.2 ⟨⟨px.le,xz.le.trans mem.2⟩,hx.le⟩)


/-- The single upward crossing gives both strict monotonicity
assertions for the gap, including the minimizing point. -/
theorem unimodal {G : ℝ → ℝ} {l r c : ℝ} (hl : l < c) (hr : c < r)
    (hc : ContinuousOn G (Ioo l r))
    (hd : ContinuousOn (deriv G) (Ioo l r))
    (hz : ∀ x ∈ Ioo l r, deriv G x = 0 → 0 < deriv (deriv G) x)
    (crit : deriv G c = 0) :
    StrictAntiOn G (Ioc l c) ∧ StrictMonoOn G (Ico c r) := by
  have left : Ioc l c ⊆ Ioo l r := fun _ h => ⟨h.1,h.2.trans_lt hr⟩
  have right : Ico c r ⊆ Ioo l r := fun _ h => ⟨hl.trans_le h.1,h.2⟩
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hc.mono left)
    rw [interior_Ioc]
    intro x hx
    have sub : Icc x c ⊆ Ioo l r := fun _ h =>
      ⟨hx.1.trans_le h.1,h.2.trans_lt hr⟩
    exact lt_of_not_ge fun he =>
      no_return hx.2 (hd.mono sub) he crit.le (fun t ht => hz t (sub ht))
  · apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono right)
    rw [interior_Ico]
    intro x hx
    have sub : Icc c x ⊆ Ioo l r := fun _ h =>
      ⟨hl.trans_le h.1,h.2.trans_lt hx.2⟩
    exact lt_of_not_ge fun he =>
      no_return hx.1 (hd.mono sub) crit.ge he (fun t ht => hz t (sub ht))

end Spectral.Crossing
