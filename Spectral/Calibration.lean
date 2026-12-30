import Spectral.Pruefer

/-! The two-mass supporting inequality. A right derivative suffices
on the open interval, allowing jumps in the derivative at atoms.
The spectral tests and the construction of the comparison curve are
analytic inputs. The integration, convexity and exclusion tests below
do not use any approximation of the spectral data. -/
noncomputable section
open MeasureTheory Set Finset
namespace Spectral.Calibration

theorem square {A V D : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ V) (hd : D^2 = A*V) (p : ℝ) :
    2*|D*p| ≤ A*p^2+V := by
  have h : 0 ≤ A*p^2+V := by positivity
  apply (sq_le_sq₀ (by positivity) h).mp
  rw [mul_pow, sq_abs, mul_pow, hd]
  linarith only [sq_nonneg (A*p^2-V)]

/-- Exact square defect, including the condition on the speed at equality. -/
theorem defect {A V D : ℝ} (hd : D^2 = A*V) (p : ℝ) :
    A*(A*p^2+V-2*|D*p|) = (A*|p|-|D|)^2 := by
  rw [abs_mul, sub_sq, mul_pow, sq_abs, sq_abs, hd]
  ring

/-- A passage between two heights costs twice the distance
measured by the primitive of D. Reversals are allowed. -/
theorem passage {a b : ℝ} {h p D A V : ℝ → ℝ}
    (hab : a ≤ b) (hc : ContinuousOn h (Icc a b)) (cd : Continuous D)
    (diff : ∀ x ∈ Ioo a b, HasDerivWithinAt h (p x) (Ioi x) x)
    (hi : IntervalIntegrable (fun x => D (h x)*p x) volume a b)
    (he : IntervalIntegrable (fun x => A x*(p x)^2+V x) volume a b)
    (ha : ∀ x ∈ Icc a b, 0 ≤ A x) (hv : ∀ x ∈ Icc a b, 0 ≤ V x)
    (hd : ∀ x ∈ Icc a b, D (h x)^2 = A x*V x) :
    2*|∫ t in h a..h b, D t| ≤ ∫ x in a..b, A x*(p x)^2+V x := by
  let J := fun y => ∫ t in h a..y, D t
  have hj (y : ℝ) : HasDerivAt J (D y) y :=
    intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
      (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt
  have cj : Continuous J := continuous_iff_continuousAt.mpr (fun y => (hj y).continuousAt)
  have de : ∀ x ∈ Ioo a b, HasDerivWithinAt (J ∘ h) (D (h x)*p x) (Ioi x) x :=
    fun x hx => (hj (h x)).comp_hasDerivWithinAt x (diff x hx)
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (cj.comp_continuousOn hc) de hi
  simp only [Function.comp_apply, J, intervalIntegral.integral_same, sub_zero] at eq
  rw [← eq]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs hab) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hi.abs.const_mul 2) he
    (fun x hx => square (ha x hx) (hv x hx) (hd x hx) _)

/-- Sum over a finite chain of peaks. F includes the full constant J.
Before the first peak and after the last it only needs to be nonnegative. -/
theorem chain {q : ℕ} {x : ℕ → ℝ} {F : ℝ → ℝ} {I : ℝ}
    (hi : ∀ i, i ≤ q → IntervalIntegrable F volume 0 (x i))
    (hl : 0 ≤ ∫ t in (0:ℝ)..x 0, F t)
    (hr : (∫ t in (0:ℝ)..x q, F t) ≤ ∫ t in (0:ℝ)..1, F t)
    (step : ∀ i, i < q → 4*I ≤ ∫ t in x i..x (i+1), F t) :
    4*(q:ℝ)*I ≤ ∫ t in (0:ℝ)..1, F t := by
  let G := fun i => ∫ t in (0:ℝ)..x i, F t
  have aux : ∀ i ∈ range q, 4*I ≤ G (i+1)-G i := by
    intro i h
    have hh := mem_range.mp h
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hi (i+1) hh) (hi i hh.le)]
    exact step i hh
  have h := Finset.sum_le_sum aux
  rw [Finset.sum_range_sub G, Finset.sum_const, card_range, nsmul_eq_mul] at h
  unfold G at h
  linarith only [h,hl,hr]

/-- The lower ground test and upper nodal test compare the two
energies with the measure evaluated on the comparison curve. -/
theorem support {A B M a b I J H G X Y q T : ℝ} (hq : 0 < q)
    (upper : H ≤ T*X) (lower : Y ≤ G)
    (mass : T*X-Y ≤ 2*q*(a*M+b))
    (path : 4*q*I ≤ H-G+J)
    (calibrated : 4*q*I-J = 2*q*(A*M+B)) :
    A*M+B ≤ a*M+b ∧ (H < T*X → A*M+B < a*M+b) := by
  have hp : 0 < 2*q := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [upper,lower,mass,path,calibrated]
  · intro ht
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ht,lower,mass,path,calibrated]

/-- A strict support at every interior point implies strict convexity,
including chords that end at the limiting purely atomic configuration. -/
theorem graph {u : ℝ} {f m : ℝ → ℝ}
    (h : ∀ z, u < z → ∀ x, u ≤ x → x ≠ z → f z + m z*(x-z) < f x) :
    StrictConvexOn ℝ (Ici u) f := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy ne s t hs ht st
  simp only [smul_eq_mul]
  change u ≤ x at hx
  change u ≤ y at hy
  let z := s*x+t*y
  have xz : x ≠ z := by
    intro e
    have e' : t*x=t*y := by unfold z at e; linarith only [e,congrArg (· * x) st]
    exact ne (mul_left_cancel₀ ht.ne' e')
  have yz : y ≠ z := by
    intro e
    have e' : s*x=s*y := by unfold z at e; linarith only [e,congrArg (· * y) st]
    exact ne (mul_left_cancel₀ hs.ne' e')
  have hz : u < z := by
    unfold z
    rcases hx.eq_or_lt with ex|lt
    · have uy := hy.lt_of_ne (ex.symm ▸ ne)
      linarith only [mul_lt_mul_of_pos_left uy ht,congrArg (· * u) st,
        congrArg (s * ·) ex]
    · linarith only [mul_lt_mul_of_pos_left lt hs, mul_le_mul_of_nonneg_left hy ht.le,
        congrArg (· * u) st]
  have le := add_lt_add (mul_lt_mul_of_pos_left (h z hz x hx xz) hs)
    (mul_lt_mul_of_pos_left (h z hz y hy yz) ht)
  have rel : s*x+t*y=z := rfl
  change f z < _
  linarith only [le,congrArg (· * f z) st,congrArg (· * (m z*z)) st,
    congrArg (· * m z) rel]

/-- The normal of the supporting line changes strictly along the graph. -/
theorem slopes {A B a b M m : ℝ} (ha : A < a)
    (h : A*M+B < a*M+b) (k : a*m+b < A*m+B) :
    m < M := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ha.le)
  linarith only [h,k]

/-- The first root of the two-mass constraint is a lower bound on
the scale for all smaller ratios. -/
theorem first_root {A B a M ρ : ℝ} (ht : 0 < M+ρ)
    (eq : B = ρ*A) (h : A*M+B ≤ a*M+ρ*a) : A ≤ a := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [h,eq]

theorem tangent {A B a M ρ : ℝ} (slope : M = -ρ) (eq : B = ρ*A)
    (strict : A*M+B < a*M+ρ*a) : False := by
  rw [slope,eq] at strict
  linarith only [strict]

/-- A finite scale bound permits outward rounding even when the
normal is only known to be close to the tangency slope. -/
theorem exclude {A B a M ρ bound : ℝ} (ha : 0 ≤ a) (cap : a ≤ bound)
    (cut : bound * max 0 (M+ρ) < A*M+B)
    (h : A*M+B ≤ a*M+ρ*a) : False := by
  have le : a*(M+ρ) ≤ bound*max 0 (M+ρ) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha).trans
      (mul_le_mul_of_nonneg_right cap (le_max_left _ _))
  linarith only [le,h,cut]

/-- An interval certificate uses one cut at its right endpoint.
No assumption on the position of a minimum within the interval. -/
theorem gap_interval {A B a M ρ d l T k g : ℝ}
    (ht : 0 < M+ρ) (h : A*M+B ≤ a*M+ρ*a)
    (hd : d ≤ (A*M+B)/(M+ρ)) (pos : 0 < d) (hk : 0 < k)
    (hl : 1 < l) (inside : l ≤ T) (bound : g < (l-1)*k*d) :
    g < (T-1)*k*a := by
  have da : d ≤ a := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h,(le_div_iff₀ ht).mp hd]
  refine bound.trans_le ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_right inside _) hk.le)
    da pos.le (mul_nonneg (sub_nonneg.mpr (hl.le.trans inside)) hk.le)

end Spectral.Calibration
