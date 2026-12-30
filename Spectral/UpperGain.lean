import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First variation along compressions of the negative measure.
Each identity for one real column can be added for the two
components of a complex solution. P and Q vary the column with
respect to the compression parameter at fixed spectral parameter. -/

noncomputable section
open MeasureTheory Set
namespace Spectral.UpperGain

def flux (Z V P Q X : ℝ → ℝ) (a t : ℝ) : ℝ :=
  Z t * Q t - V t * P t - (a^2 * (Z t)^2 - (V t)^2) * X t

variable {Z V P Q X : ℝ → ℝ} {a m l v t u : ℝ}

theorem flux_derivative (dx : HasDerivAt X u t)
    (dz : HasDerivAt Z (V t*v*u) t)
    (dv : HasDerivAt V (a^2*Z t*v*u+l*m*Z t) t)
    (dp : HasDerivAt P (Q t*v*u+V t*u) t)
    (dq : HasDerivAt Q (a^2*P t*v*u+a^2*Z t*u+l*m*P t) t) :
    HasDerivAt (flux Z V P Q X a) (2*l*m*X t*Z t*V t) t := by
  unfold flux
  convert ((dz.mul dq).sub (dv.mul dp)).sub
    ((((dz.pow 2).const_mul (a^2)).sub (dv.pow 2)).mul dx) using 1
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem compression {U : ℝ → ℝ} (cx : Continuous X) (cz : Continuous Z)
    (cv : Continuous V)
    (ode : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt X (U t) t ∧
      HasDerivAt Z (V t*v*U t) t ∧
      HasDerivAt V (a^2*Z t*v*U t+l*m*Z t) t ∧
      HasDerivAt P (Q t*v*U t+V t*U t) t ∧
      HasDerivAt Q (a^2*P t*v*U t+a^2*Z t*U t+l*m*P t) t) :
    flux Z V P Q X a 1 - flux Z V P Q X a 0 =
      ∫ t in (0:ℝ)..1, 2*l*m*X t*Z t*V t := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    obtain ⟨dx,dz,dv,dp,dq⟩ := ode t ht
    exact flux_derivative dx dz dv dp dq
  · exact (((continuous_const.mul cx).mul cz).mul cv).intervalIntegrable 0 1

theorem field_derivative (dz : HasDerivAt Z (V t*v*u) t)
    (dv : HasDerivAt V (a^2*Z t*v*u+l*m*Z t) t) :
    HasDerivAt (fun s => 2*l*(Z s * V s))
      (2*v*(l*((V t)^2+a^2*(Z t)^2))*u+2*m*l^2*(Z t)^2) t := by
  convert (dz.mul dv).const_mul (2*l) using 1
  ring

theorem mass_moment : (∫ t in (0:ℝ)..1, (t-1/2)^2) = 1/12 := by
  have d : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => (s-1/2)^3/3) ((t-1/2)^2) t := by
    intro t _
    convert ((((hasDerivAt_id' t).sub_const (1/2:ℝ)).pow 3).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((continuous_id'.sub continuous_const).pow 2).intervalIntegrable _ _)]
  norm_num

theorem leading_gain (r h : ℝ) :
    (∫ v in (0:ℝ)..1, (2*r*h^2*(1-v))*(∫ t in (0:ℝ)..1, (t-1/2)^2)) =
      r*h^2/12 := by
  rw [mass_moment]
  have d : ∀ v ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => (r*h^2/12)*(2*x-x^2)) (2*r*h^2*(1-v)*(1/12)) v := by
    intro v _
    convert (((hasDerivAt_id' v).const_mul 2).sub
      ((hasDerivAt_id' v).pow 2)).const_mul (r*h^2/12) using 1
    ring
  have c : Continuous (fun v : ℝ => 2*r*h^2*(1-v)*(1/12)) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  ring

end Spectral.UpperGain
