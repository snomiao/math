import Spectral.Transversality

/-! First and second spatial derivatives of the perturbing field.
All functions are defined on the line. Boundary data below are imposed
only at zero and one. No division by an eigenfunction is required. -/
noncomputable section
open MeasureTheory
namespace Spectral.Contrast

structure Profile where
  w : ℝ → ℝ
  dw : ℝ → ℝ
  diff : ∀ x, HasDerivAt w (dw x) x
  cd : Continuous dw

structure Mode (a t : ℝ) (p : Profile) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v ((a^2-t*p.w x)*u x) x

/-- The third order equation for a product of solutions at z. -/
structure Wave (a z : ℝ) (p : Profile) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ
  df : ∀ x, HasDerivAt f (g x) x
  dg : ∀ x, HasDerivAt g (j x) x
  dj : ∀ x, HasDerivAt j
    (4*(a^2-z*p.w x)*g x-2*z*p.dw x*f x) x

variable {a z t : ℝ} {p : Profile}

lemma Profile.cw (p : Profile) : Continuous p.w :=
  continuous_iff_continuousAt.mpr fun x => (p.diff x).continuousAt

lemma Mode.cu (U : Mode a t p) : Continuous U.u :=
  continuous_iff_continuousAt.mpr fun x => (U.du x).continuousAt

lemma Wave.cf (F : Wave a z p) : Continuous F.f :=
  continuous_iff_continuousAt.mpr fun x => (F.df x).continuousAt

lemma Wave.cg (F : Wave a z p) : Continuous F.g :=
  continuous_iff_continuousAt.mpr fun x => (F.dg x).continuousAt

def Wave.product (U V : Mode a z p) : Wave a z p where
  f x := U.u x*V.u x
  g x := U.v x*V.u x+U.u x*V.v x
  j x := 2*(U.v x*V.v x+(a^2-z*p.w x)*(U.u x*V.u x))
  df x := (U.du x).mul (V.du x)
  dg x := by
    convert ((U.dv x).mul (V.du x)).add ((U.du x).mul (V.dv x)) using 1
    ring
  dj x := by
    have q := (hasDerivAt_const x (a^2)).sub ((p.diff x).const_mul z)
    convert (((U.dv x).mul (V.dv x)).add (q.mul ((U.du x).mul (V.du x)))).const_mul 2 using 1
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring

def Wave.mix (F G : Wave a z p) (b c : ℝ) : Wave a z p where
  f x := b*F.f x+c*G.f x
  g x := b*F.g x+c*G.g x
  j x := b*F.j x+c*G.j x
  df x := ((F.df x).const_mul b).add ((G.df x).const_mul c)
  dg x := ((F.dg x).const_mul b).add ((G.dg x).const_mul c)
  dj x := by
    convert ((F.dj x).const_mul b).add ((G.dj x).const_mul c) using 1
    ring

def Wave.osc (F : Wave a z p) (x : ℝ) :=
  F.f x*F.j x/2 - F.g x^2/4 - (a^2-z*p.w x)*F.f x^2

theorem Wave.osc_deriv (F : Wave a z p) (x : ℝ) :
    HasDerivAt F.osc 0 x := by
  have q := (hasDerivAt_const x (a^2)).sub ((p.diff x).const_mul z)
  have e := ((((F.df x).mul (F.dj x)).div_const 2).sub
    (((F.dg x).pow 2).div_const 4)).sub (q.mul ((F.df x).pow 2))
  convert e using 1
  simp only [Pi.pow_apply, Pi.sub_apply]
  ring

def Wave.h (F : Wave a z p) (x : ℝ) := 2*p.w x*F.g x+p.dw x*F.f x

theorem Wave.ch (F : Wave a z p) : Continuous F.h :=
  ((continuous_const.mul p.cw).mul F.cg).add (p.cd.mul F.cf)

def Wave.closed (F : Wave a z p) : Prop :=
  F.f 1 = F.f 0 ∧ F.g 1 = F.g 0 ∧ F.j 1 = F.j 0

def Mode.ends (U : Mode a t p) (sign : ℝ) : Prop :=
  U.u 1 = sign*U.u 0 ∧ U.v 1 = sign*U.v 0

lemma primitive_zero {r : ℝ} (hr : r ≠ 0) {f g : ℝ → ℝ} (cg : Continuous g)
    (d : ∀ x : ℝ, HasDerivAt f (r*g x) x) (e : f 1 = f 0) :
    (∫ x in (0:ℝ)..1, g x) = 0 := by
  have der : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt f ((fun y => r*g y) x) x :=
    fun x _ => d x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((continuous_const.mul cg).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,e,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left hr

theorem Wave.mean_zero (F : Wave a z p) (hz : z ≠ 0) (hc : F.closed) :
    (∫ x in (0:ℝ)..1, F.h x) = 0 := by
  apply primitive_zero (r := -2*z) (by positivity) (f := fun x => F.j x-4*a^2*F.f x) F.ch
  · intro x
    convert (F.dj x).sub ((F.df x).const_mul (4*a^2)) using 1
    unfold h
    ring
  · rw [hc.1,hc.2.2]

variable (F : Wave a z p) (U V : Mode a t p)

def shift (x : ℝ) := F.f x*U.v x-F.g x*U.u x/2
def shiftSlope (x : ℝ) :=
  F.g x*U.v x/2+((a^2-t*p.w x)*F.f x-F.j x/2)*U.u x

theorem shift_diff (x : ℝ) : HasDerivAt (shift F U) (shiftSlope F U x) x := by
  convert ((F.df x).mul (U.dv x)).sub (((F.dg x).mul (U.du x)).div_const 2) using 1
  unfold shiftSlope
  ring

theorem intertwine (x : ℝ) :
    HasDerivAt (shiftSlope F U)
      ((a^2-t*p.w x)*shift F U x-(t-z)*F.h x*U.u x) x := by
  have q := (hasDerivAt_const x (a^2)).sub ((p.diff x).const_mul t)
  have de := (((F.dg x).mul (U.dv x)).div_const 2).add
    (((q.mul (F.df x)).sub ((F.dj x).div_const 2)).mul (U.du x))
  convert de using 1
  unfold shift Wave.h
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-- The entire eigenspace block vanishes, including the mixed entry. -/
theorem block_zero (hne : t ≠ z) (hw : p.w 1 = p.w 0)
    (hf : F.closed) {s : ℝ} (hs : s^2 = 1) (hu : U.ends s) (hv : V.ends s) :
    (∫ x in (0:ℝ)..1, F.h x * U.u x * V.u x) = 0 := by
  let J := fun x => shift F U x * V.v x - shiftSlope F U x * V.u x
  apply primitive_zero (sub_ne_zero.mpr hne) (f := J) ((F.ch.mul U.cu).mul V.cu)
  · intro x
    convert ((shift_diff F U x).mul (V.dv x)).sub
      ((intertwine F U x).mul (V.du x)) using 1
    ring
  · calc
      J 1 = s^2 * J 0 := by
        unfold J shift shiftSlope
        rw [hw,hu.1,hu.2,hv.1,hv.2,hf.1,hf.2.1,hf.2.2]
        ring
      _ = J 0 := by rw [hs,one_mul]


theorem Wave.osc_constant (F : Wave a z p) (x y : ℝ) :
    F.osc x = F.osc y :=
  is_const_of_deriv_eq_zero (fun s => (F.osc_deriv s).differentiableAt)
    (fun s => (F.osc_deriv s).deriv) x y

section Flat
variable {α β k : ℝ} (X : Wave a α p) (Y : Wave a β p)
    (flat : ∀ x, Y.f x-X.f x=k)

include flat in
theorem flat_jets (x : ℝ) : Y.g x = X.g x ∧ Y.j x = X.j x ∧
    β*Y.h x = α*X.h x := by
  have e : (fun r => Y.f r-X.f r) = fun _ => k := funext flat
  have e₁ (s : ℝ) : Y.g s = X.g s := by
    have step := (Y.df s).sub (X.df s)
    change HasDerivAt (fun r => Y.f r-X.f r) _ s at step
    rw [e] at step
    exact sub_eq_zero.mp (step.unique (hasDerivAt_const _ _))
  have e₂ (s : ℝ) : Y.j s = X.j s := by
    have step := Y.dg s
    rw [funext e₁] at step
    exact step.unique (X.dg s)
  have step := Y.dj x
  rw [funext e₂] at step
  have e₃ := step.unique (X.dj x)
  refine ⟨e₁ x,e₂ x,?_⟩
  unfold Wave.h
  rw [e₁ x] at e₃ ⊢
  linarith only [e₃]

/-- The auxiliary profile solves the product equation at an arbitrary
nonzero spectral parameter. -/
def auxiliaryWave (flat' : ∀ x, Y.f x-X.f x=k) (hz : z ≠ 0) : Wave a z p where
  f x := β*Y.f x-α*X.f x-α*β*k/z
  g x := β*Y.g x-α*X.g x
  j x := β*Y.j x-α*X.j x
  df x := (((Y.df x).const_mul β).sub ((X.df x).const_mul α)).sub_const _
  dg x := ((Y.dg x).const_mul β).sub ((X.dg x).const_mul α)
  dj x := by
    obtain ⟨e,_,h⟩ := flat_jets X Y flat' x
    unfold Wave.h at h
    convert ((Y.dj x).const_mul β).sub ((X.dj x).const_mul α) using 1
    rw [← flat' x,e]
    rw [e] at h
    field_simp
    linarith only [congrArg (fun r => 2*(α+β-z)*r) h]

theorem auxiliary_positive (flat' : ∀ x, Y.f x-X.f x=k)
    (ha : 0 < α) (hab : α < β) (haz : α < z)
    (hk : 0 ≤ k) (hx : ∀ x, 0 ≤ X.f x) (hy : ∀ x, 0 < Y.f x) (x : ℝ) :
    0 < (auxiliaryWave X Y flat' (ha.trans haz).ne').f x := by
  change 0 < β*Y.f x-α*X.f x-α*β*k/z
  have hb := ha.trans hab
  have hz := ha.trans haz
  rw [sub_pos,div_lt_iff₀ hz]
  rcases hk.eq_or_lt with e|h
  · have he := flat' x
    rw [← e] at he ⊢
    rw [← sub_eq_zero.mp he]
    linarith only [mul_pos (mul_pos (sub_pos.mpr hab) (hy x)) hz]
  · rw [← flat' x]
    have hi := mul_pos (mul_pos hb h) (sub_pos.mpr haz)
    rw [← flat' x] at hi
    linarith only [hi,mul_nonneg (mul_nonneg (sub_pos.mpr hab).le (hx x)) hz.le]

end Flat

end Spectral.Contrast
