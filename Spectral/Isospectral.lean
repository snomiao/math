import Spectral.Pruefer
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A first-order variation preserving every level, the mean and
the integral of the square root. Use angular distance as independent
variable. The frequency weights in the reduced equation are given
as analytic inputs. -/
noncomputable section
open Real MeasureTheory Set
namespace Spectral.Isospectral

variable {a b z T : ℝ} {V V' : ℝ → ℝ}

def transport (V V' X X' : ℝ → ℝ) (x : ℝ) :=
  2*V x*X' x+V' x*X x

structure Wave (V : ℝ → ℝ) (z a T : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  df : ∀ x, HasDerivAt f (g x) x
  dg : ∀ x, HasDerivAt g ((z-a*V x)*f x) x
  vf : f T = f 0
  vg : g T = g 0

structure Product (V V' : ℝ → ℝ) (z a T : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  df : ∀ x, HasDerivAt f (g x) x
  dg : ∀ x, HasDerivAt g (h x) x
  dh : ∀ x, HasDerivAt h (4*z*g x-2*a*transport V V' f g x) x
  vf : f T = f 0
  vg : g T = g 0
  vh : h T = h 0

def product (dv : ∀ x, HasDerivAt V (V' x) x) (per : V T = V 0)
    (u v : Wave V z a T) : Product V V' z a T where
  f x := u.f x*v.f x
  g x := u.g x*v.f x+u.f x*v.g x
  h x := 2*(z-a*V x)*(u.f x*v.f x)+2*(u.g x*v.g x)
  df x := (u.df x).mul (v.df x)
  dg x := by
    convert ((u.dg x).mul (v.df x)).add ((u.df x).mul (v.dg x)) using 1
    ring
  dh x := by
    have c := ((dv x).const_mul a).const_sub z
    convert (((c.const_mul 2).mul ((u.df x).mul (v.df x))).add
      (((u.dg x).mul (v.dg x)).const_mul 2)) using 1
    unfold transport
    simp only [Pi.mul_apply]
    ring
  vf := by rw [u.vf,v.vf]
  vg := by rw [u.vf,u.vg,v.vf,v.vg]
  vh := by rw [u.vf,u.vg,v.vf,v.vg,per]

variable (X : Product V V' z a T) (Y : Product V V' z b T)

def tangent := transport V V' X.f X.g

theorem cont (dv : ∀ x, HasDerivAt V (V' x) x) (cv : Continuous V') :
    Continuous (tangent X) := by
  have c : Continuous V := continuous_iff_continuousAt.mpr (fun x => (dv x).continuousAt)
  have cf : Continuous X.f := continuous_iff_continuousAt.mpr (fun x => (X.df x).continuousAt)
  have cg : Continuous X.g := continuous_iff_continuousAt.mpr (fun x => (X.dg x).continuousAt)
  unfold tangent transport
  fun_prop

theorem mean (ha : 0 < a) (dv : ∀ x, HasDerivAt V (V' x) x) (cv : Continuous V') :
    (∫ x in (0:ℝ)..T, tangent X x) = 0 := by
  have d : ∀ x ∈ uIcc 0 T, HasDerivAt (fun x => X.h x-4*z*X.f x)
      ((-2*a)*tangent X x) x := by
    intro x _
    convert (X.dh x).sub ((X.df x).const_mul (4*z)) using 1
    unfold tangent
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((continuous_const.mul (cont X dv cv)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,X.vh,X.vf,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) ha.ne')

theorem ground (dv : ∀ x, HasDerivAt V (V' x) x) (cv : Continuous V') (per : V T = V 0) :
    (∫ x in (0:ℝ)..T, tangent X x*X.f x) = 0 := by
  have cf : Continuous X.f := continuous_iff_continuousAt.mpr (fun x => (X.df x).continuousAt)
  have d : ∀ x ∈ uIcc 0 T, HasDerivAt (fun x => V x*X.f x^2)
      (tangent X x*X.f x) x := by
    intro x _
    convert (dv x).mul ((X.df x).pow 2) using 1
    unfold tangent transport
    simp only [Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((cont X dv cv).mul cf).intervalIntegrable _ _),per,X.vf,sub_self]

theorem length (dv : ∀ x, HasDerivAt V (V' x) x) (cv : Continuous V') (per : V T = V 0)
    (pos : ∀ x, 0 < V x) :
    (∫ x in (0:ℝ)..T, tangent X x / √(V x)) = 0 := by
  have c : Continuous V := continuous_iff_continuousAt.mpr (fun x => (dv x).continuousAt)
  have hp : ∀ x, 0 < √(V x) := fun x => Real.sqrt_pos_of_pos (pos x)
  have d : ∀ x ∈ uIcc 0 T, HasDerivAt (fun x => 2*√(V x)*X.f x)
      (tangent X x/√(V x)) x := by
    intro x _
    convert (((dv x).sqrt (pos x).ne').const_mul 2).mul (X.df x) using 1
    unfold tangent transport
    have hx := hp x
    field_simp
    rw [Real.sq_sqrt (pos x).le]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((cont X dv cv).div c.sqrt (fun x => (hp x).ne')).intervalIntegrable _ _),per,X.vf,sub_self]

def concomitant (x : ℝ) :=
  X.h x*Y.f x-X.g x*Y.g x+X.f x*Y.h x-4*z*(X.f x*Y.f x)+4*b*V x*(X.f x*Y.f x)

theorem higher (ne : b ≠ a) (dv : ∀ x, HasDerivAt V (V' x) x) (cv : Continuous V')
    (per : V T = V 0) : (∫ x in (0:ℝ)..T, tangent X x*Y.f x) = 0 := by
  have cy : Continuous Y.f := continuous_iff_continuousAt.mpr (fun x => (Y.df x).continuousAt)
  have d : ∀ x ∈ uIcc 0 T, HasDerivAt (concomitant X Y)
      (2*(b-a)*(tangent X x*Y.f x)) x := by
    intro x _
    have df := (X.df x).mul (Y.df x)
    unfold concomitant
    convert (((((X.dh x).mul (Y.df x)).sub ((X.dg x).mul (Y.dg x))).add
      ((X.df x).mul (Y.dh x))).sub (df.const_mul (4*z))).add
      (((dv x).const_mul (4*b)).mul df) using 1
    unfold tangent transport
    simp only [Pi.mul_apply]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((continuous_const.mul ((cont X dv cv).mul cy)).intervalIntegrable _ _)
  unfold concomitant at e
  rw [intervalIntegral.integral_const_mul,X.vf,X.vg,X.vh,Y.vf,Y.vg,Y.vh,per,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))

/-- The resonant monomial is invariant under translations but its
angular speed for the additional tangent field is nonzero. -/
theorem speed {k : ℝ} (hz : 0 < z) (hk : 1 < k) :
    0 < k*(1+4*z)-(k+4*z/k) := by
  have hk' := zero_lt_one.trans hk
  apply pos_of_mul_pos_right _ hk'.le
  have hs : 0 < k^2-1 := by nlinarith
  have h : k*(k*(1+4*z)-(k+4*z/k)) = 4*z*(k^2-1) := by
    field_simp
    ring
  rw [h]
  positivity

theorem vanishing {k c : ℝ} (hz : 0 < z) (hk : 1 < k)
    (invariant : (k*(1+4*z)-(k+4*z/k))*c = 0) : c = 0 :=
  (mul_eq_zero.mp invariant).resolve_left (speed hz hk).ne'

end Spectral.Isospectral
