import Spectral.Pruefer
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The nonnegative-mean gap. The length variation, the weighted
equations and the two endpoint limits enter as analytic hypotheses.
The hyperbolic multiplier is integrated with one-sided derivatives to
allow a jump in the negative density. -/
noncomputable section
open Real Filter Set MeasureTheory Topology
namespace Spectral.Phase

/-- The first variation in the cut isolates M = 1. -/
theorem interior_cut {s A B M : ℝ} (hs : 0 < s) (ha : 0 < A)
    (variation : B = -M*A) (crit : s*(A+B) = 0) : M = 1 := by
  have eq := (mul_eq_zero.mp crit).resolve_left hs.ne'
  apply mul_right_cancel₀ ha.ne'
  linarith only [variation,eq]

/-- A continuous minimum over an interval must occur at an endpoint
if every interior local minimum has been excluded. -/
theorem endpoints {f : ℝ → ℝ} {a x b : ℝ} (ha : a < x) (hb : x < b)
    (hc : ContinuousOn f (Icc a b))
    (no : ∀ y ∈ Ioo a b, ¬IsLocalMin f y) :
    min (f a) (f b) < f x := by
  have hab := ha.trans hb
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have strict : f y < f x := by
    refine (hmin (show x ∈ Icc a b from ⟨ha.le,hb.le⟩)).lt_of_ne ?_
    intro eq
    have hm : IsMinOn f (Icc a b) x := fun _ hz => eq.ge.trans (hmin hz)
    exact no x ⟨ha,hb⟩ (hm.isLocalMin (Icc_mem_nhds ha hb))
  rcases hy.1.eq_or_lt with h|h
  · exact lt_of_le_of_lt (min_le_left _ _) (h.symm ▸ strict)
  rcases hy.2.eq_or_lt with h'|h'
  · exact lt_of_le_of_lt (min_le_right _ _) (h' ▸ strict)
  exact (no y ⟨h,h'⟩ (hmin.isLocalMin (Icc_mem_nhds h h'))).elim

/-- The zero boundary contribution used to turn the polynomial
inequality into an integral sign test. -/
theorem corrected_deriv {k : ℝ → ℝ} {x w d : ℝ} (hw : w = 1-x^2)
    (hk : HasDerivAt k (-2*x*d) x) :
    HasDerivAt (fun v => v*(1-v^2)*k v)
      ((3*w-2)*k x-2*w*(1-w)*d) x := by
  convert ((hasDerivAt_id' x).mul
    (((hasDerivAt_id' x).pow 2).const_sub (1:ℝ))).mul hk using 1
  rw [hw]
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

/-- Trial energy of the hyperbolic sine in dimensionless units. -/
theorem trial (H : ℝ) :
    (∫ t in 0..H, cosh t^2+sinh t^2) = sinh H*cosh H := by
  have hd : ∀ x ∈ uIcc 0 H, HasDerivAt (fun t => sinh t*cosh t)
      (cosh x^2+sinh x^2) x := by
    intro x _
    convert (hasDerivAt_sinh x).mul (hasDerivAt_cosh x) using 1
    ring
  have hi : Continuous (fun t => cosh t^2+sinh t^2) :=
    (continuous_cosh.pow 2).add (continuous_sinh.pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp

theorem cosh_twice (x : ℝ) : cosh (2*x) = 1+2*sinh x^2 := by
  rw [cosh_two_mul]
  linarith only [cosh_sq_sub_sinh_sq x]

/-- Multiply D'' - 4D = -2J + 2V by cosh(2x). -/
theorem multiplier {D p V : ℝ → ℝ} {J H A M : ℝ} (h : 0 ≤ H)
    (cd : ContinuousOn D (Icc 0 H)) (cp : ContinuousOn p (Icc 0 H))
    (hd : ∀ x ∈ Ioo 0 H, HasDerivWithinAt D (p x) (Ioi x) x)
    (hp : ∀ x ∈ Ioo 0 H,
      HasDerivWithinAt p (4*D x-2*J+2*V x) (Ioi x) x)
    (iv : IntervalIntegrable V volume 0 H)
    (iw : IntervalIntegrable (fun x => V x*sinh x^2) volume 0 H)
    (beginning : p 0 = 0) (ending : p H = -2*A*M) :
    J/2*sinh (2*H)-A*M*cosh (2*H) =
      D H*sinh (2*H)+(∫ x in 0..H, V x)+2*(∫ x in 0..H, V x*sinh x^2) := by
  let W := fun x => p x*cosh (2*x)+(J-2*D x)*sinh (2*x)
  have c : Continuous (fun x : ℝ => 2*x) := continuous_const.mul continuous_id
  have cw : ContinuousOn W (Icc 0 H) :=
    (cp.mul (continuous_cosh.comp c).continuousOn).add
      ((continuousOn_const.sub (continuousOn_const.mul cd)).mul
        (continuous_sinh.comp c).continuousOn)
  have derivW : ∀ x ∈ Ioo 0 H, HasDerivWithinAt W
      (2*V x+4*(V x*sinh x^2)) (Ioi x) x := by
    intro x hx
    have dt := (hasDerivAt_id' x).const_mul (2:ℝ)
    convert ((hp x hx).mul dt.cosh.hasDerivWithinAt).add
      ((((hd x hx).const_mul 2).const_sub J).mul dt.sinh.hasDerivWithinAt) using 1
    rw [cosh_twice]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h cw derivW
    ((iv.const_mul 2).add (iw.const_mul 4))
  rw [intervalIntegral.integral_add (iv.const_mul 2) (iw.const_mul 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  simp only [W,beginning,ending,mul_zero,sinh_zero,zero_mul,add_zero,sub_zero] at hi
  linarith only [hi]

/-- The trial inequality and the mass ordering give the strict sign
including the zero-mean case B = A. -/
theorem compare {A B H J M ρ D I : ℝ} (ha : 0 < A) (hb : 0 ≤ B)
    (hh : 0 < H) (cap : B ≤ A) (balance : B = ρ*A) (hi : 0 ≤ I)
    (crit : B < A*D)
    (test : A*sinh H^2 ≤ sinh H*cosh H+I)
    (identity : J/2*sinh (2*H)-A*M*cosh (2*H) = D*sinh (2*H)+B+2*I) :
    2*A*(M+ρ)*cosh (2*H) < J*sinh (2*H) := by
  have hp := sinh_pos_iff.mpr (show 0 < 2*H by positivity)
  have lt : B*sinh (2*H) < A*D*sinh (2*H) := mul_lt_mul_of_pos_right crit hp
  rw [sinh_two_mul] at lt
  have key : 2*B*sinh H^2 < D*sinh (2*H)+2*I := by
    rw [sinh_two_mul]
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [lt,mul_le_mul_of_nonneg_left test hb,
      mul_le_mul_of_nonneg_right cap hi]
  have eq := congrArg (fun x => 2*x*cosh (2*H)) balance
  rw [cosh_twice] at identity eq ⊢
  linarith only [identity,eq,key]


/-- The product rule handles the moving ratio and the moving scale
simultaneously. The contact equation cancels the ratio derivative. -/
theorem product_sign {s A : ℝ → ℝ} {H c M ρ J m da ds : ℝ}
    (hc : 0 < c) (hs : 0 < s H) (hp : 0 < M+ρ)
    (hA : HasDerivAt A da H) (hr : HasDerivAt s ds H)
    (length : (M+ρ)*da+m*ds = -J) (crit : s H*m = A H*(M+ρ))
    (ineq : 2*A H*(M+ρ)*cosh (2*H) < J*sinh (2*H)) :
    deriv (fun x => c*(s x*A x*sinh (2*x))) H < 0 := by
  have hd := (((hr.mul hA).mul
    ((hasDerivAt_id' H).const_mul 2).sinh).const_mul c).deriv
  simp only [Pi.mul_apply] at hd
  rw [hd]
  apply mul_neg_of_pos_of_neg hc
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [congrArg (fun x => x*s H*sinh (2*H)) length,
    congrArg (fun x => x*ds*sinh (2*H)) crit, mul_lt_mul_of_pos_left ineq hs]

/-- A bracket of the normalized gap and the negative derivative
determine the unique switch and the winning side everywhere. -/
theorem transition {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn f (Ioi 0)) (hd : ∀ t, 0 < t → deriv f t < 0)
    (left : 1 < f a) (right : f b < 1) :
    ∃ x ∈ Ioo a b, f x = 1 ∧
      (∀ y, 0 < y → y < x → 1 < f y) ∧
      (∀ y, x < y → f y < 1) ∧
      (∀ y, 0 < y → f y = 1 → y = x) := by
  have anti : StrictAntiOn f (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) hc
    rw [interior_Ioi]
    exact hd
  have sub : Icc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_le h.1
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' hab.le
    (hc.mono sub) (show (1:ℝ) ∈ Icc (f b) (f a) from ⟨right.le,left.le⟩)
  have pos : 0 < x := sub hx
  have xa : a < x := hx.1.lt_of_ne (by intro e; rw [e,eq] at left; exact lt_irrefl _ left)
  have xb : x < b := hx.2.lt_of_ne (by intro e; rw [← e,eq] at right; exact lt_irrefl _ right)
  refine ⟨x,⟨xa,xb⟩,eq,?_,?_,?_⟩
  · intro y hy h
    exact eq ▸ (anti hy pos h)
  · intro y h
    exact eq ▸ (anti pos (pos.trans h) h)
  · intro y hy fy
    exact anti.injOn hy pos (fy.trans eq.symm)

end Spectral.Phase
