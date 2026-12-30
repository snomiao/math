import Spectral.Pruefer

/-! Squared solutions and a conservation law for two distinct levels.
The system is linear in the three quantities, so it applies to
nonnegative weighted sums over a repeated eigenvalue as well. -/

noncomputable section
open Set Filter MeasureTheory
namespace Spectral.Contrast

abbrev unit := Icc (0:ℝ) 1
abbrev inside := Ioo (0:ℝ) 1

structure Triple (a t : ℝ) (w : ℝ → ℝ) where
  S : ℝ → ℝ
  J : ℝ → ℝ
  K : ℝ → ℝ
  cS : Continuous S
  cK : Continuous K
  dS : ∀ x ∈ inside, HasDerivAt S (J x) x
  dJ : ∀ x ∈ inside, HasDerivAt J (2*(K x+(a^2-t*w x)*S x)) x
  dK : ∀ x ∈ inside, HasDerivAt K ((a^2-t*w x)*J x) x

variable {a m n : ℝ} {w : ℝ → ℝ}

/-- The three quantities of a scalar solution are the square, its
derivative and the square of the derivative. -/
def square {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (du : ∀ x ∈ inside, HasDerivAt u (v x) x)
    (dv : ∀ x ∈ inside, HasDerivAt v ((a^2-m*w x)*u x) x) : Triple a m w where
  S x := (u x)^2
  J x := 2*u x*v x
  K x := (v x)^2
  cS := by fun_prop
  cK := by fun_prop
  dS x h := by
    convert (du x h).pow 2 using 1
    norm_num
  dJ x h := by
    convert ((du x h).const_mul 2).mul (dv x h) using 1
    ring
  dK x h := by
    convert (dv x h).pow 2 using 1
    norm_num
    ring

def mix (X Y : Triple a m w) (r s : ℝ) : Triple a m w where
  S x := r*X.S x+s*Y.S x
  J x := r*X.J x+s*Y.J x
  K x := r*X.K x+s*Y.K x
  cS := (continuous_const.mul X.cS).add (continuous_const.mul Y.cS)
  cK := (continuous_const.mul X.cK).add (continuous_const.mul Y.cK)
  dS x h := ((X.dS x h).const_mul r).add ((Y.dS x h).const_mul s)
  dJ x h := by
    convert ((X.dJ x h).const_mul r).add ((Y.dJ x h).const_mul s) using 1
    ring
  dK x h := by
    convert ((X.dK x h).const_mul r).add ((Y.dK x h).const_mul s) using 1
    ring

variable (X : Triple a m w) (Y : Triple a n w)

def H (x : ℝ) := n*Y.S x-m*X.S x

def auxiliary (x : ℝ) := Y.K x-X.K x+a^2*(Y.S x-X.S x)

lemma cH : Continuous (H X Y) := (continuous_const.mul Y.cS).sub (continuous_const.mul X.cS)

lemma cAux : Continuous (auxiliary X Y) :=
  (Y.cK.sub X.cK).add (continuous_const.mul (Y.cS.sub X.cS))

lemma jets {c : ℝ} (flat : ∀ x ∈ inside, Y.S x-X.S x = c) (x : ℝ) (hx : x ∈ inside) :
    Y.J x = X.J x ∧ auxiliary X Y x = H X Y x * w x := by
  have first : ∀ z ∈ inside, Y.J z = X.J z := by
    intro z hz
    have e : Y.S-X.S =ᶠ[nhds z] fun _ => c := by
      filter_upwards [isOpen_Ioo.eventually_mem hz] with y hy
      exact flat y hy
    exact sub_eq_zero.mp (((Y.dS z hz).sub (X.dS z hz)).unique
      ((hasDerivAt_const z c).congr_of_eventuallyEq e))
  have eq : Y.J =ᶠ[nhds x] X.J := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
    exact first y hy
  refine ⟨first x hx,?_⟩
  have e := (Y.dJ x hx).unique ((X.dJ x hx).congr_of_eventuallyEq eq)
  unfold auxiliary H
  linarith

lemma flux {c : ℝ} (flat : ∀ x ∈ inside, Y.S x-X.S x = c) (x : ℝ) (hx : x ∈ inside) :
    HasDerivAt (fun z => auxiliary X Y z * H X Y z) 0 x := by
  obtain ⟨eq,bal⟩ := jets X Y flat x hx
  have df := ((Y.dK x hx).sub (X.dK x hx)).add
    (((Y.dS x hx).sub (X.dS x hx)).const_mul (a^2))
  have dg := ((Y.dS x hx).const_mul n).sub ((X.dS x hx).const_mul m)
  change HasDerivAt (auxiliary X Y) _ x at df
  change HasDerivAt (H X Y) _ x at dg
  convert df.mul dg using 1
  rw [bal,eq]
  ring

/-- No derivative of the weight is taken in proving the conservation
law. Only continuity is needed at the endpoints. -/
theorem invariant (hw : Continuous w) {c : ℝ}
    (flat : ∀ x ∈ inside, Y.S x-X.S x = c) :
    ∃ C : ℝ, ∀ x ∈ unit, (H X Y x)^2 * w x = C := by
  let f := fun x => auxiliary X Y x * H X Y x
  have cf : Continuous f := (cAux X Y).mul (cH X Y)
  have eq : EqOn (fun x => (H X Y x)^2 * w x) (fun _ => f 0) inside := by
    intro x hx
    have deriv : ∀ z ∈ Ioo (0:ℝ) x, HasDerivAt f ((fun _ => (0:ℝ)) z) z :=
      fun z hz => flux X Y flat z ⟨hz.1,hz.2.trans hx.2⟩
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0)
      hx.1 cf.continuousOn deriv
    have fe := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
      (sub_ne_zero.mpr (ne_of_gt hx.1)))
    change (H X Y x)^2*w x = f 0
    rw [← fe]
    unfold f
    rw [(jets X Y flat x hx).2]
    ring
  have ext := eq.closure (((cH X Y).pow 2).mul hw) continuous_const
  rw [inside,closure_Ioo zero_ne_one] at ext
  exact ⟨f 0, fun _ h => ext h⟩

theorem nonconstant (hw : Continuous w)
    (pos : ∃ x ∈ unit, 0 < w x) (neg : ∃ x ∈ unit, w x < 0)
    (moment : 0 < ∫ x in (0:ℝ)..1, H X Y x*w x) :
    ¬ ∃ c : ℝ, ∀ x ∈ inside, Y.S x-X.S x = c := by
  rintro ⟨c,flat⟩
  obtain ⟨C,he⟩ := invariant X Y hw flat
  obtain ⟨x,hx,hxp⟩ := pos
  obtain ⟨y,hy,hyn⟩ := neg
  have hz : C = 0 :=
    le_antisymm ((he y hy).symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hyn.le))
      ((mul_nonneg (sq_nonneg _) hxp.le).trans_eq (he x hx))
  have h : EqOn (fun z => H X Y z*w z) (fun _ => (0:ℝ)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro z h
    rcases mul_eq_zero.mp ((he z h).trans hz) with e|e
    · exact mul_eq_zero_of_left (sq_eq_zero_iff.mp e) _
    · exact mul_eq_zero_of_right _ e
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_zero] at moment
  exact (lt_irrefl _) moment

end Spectral.Contrast
