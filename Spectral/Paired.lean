import Spectral.Pole

/-! Comparisons for a singular ground radius. The flux and gauge
formulas are scalar identities. The final step minimizes the
one-variable objective at an arbitrary real exponent. -/
noncomputable section
open Real
namespace Spectral.Paired

/-- Substitution in the pencil after integrating the slope derivative
by parts. Here u,v are a real test function and its derivative. -/
theorem gauge (b u v p l a k g : ℝ) :
    (v+b*l*u)^2+(a^2-b*(a^2+k^2-p^2+g))*u^2-2*b*(p+l)*u*(v+b*l*u) =
    (v-b*p*u)^2+((1-b)*a^2-b*k^2-b*(b-1)*p^2-b^2*((p+l)^2-p^2)-b*g)*u^2 := by
  ring

/-- Subtracting the bilinear form with the exponential inserted
on just one argument. A is the old coefficient after completing
the square. -/
theorem matrix (b p l u v A g : ℝ) :
    (v-b*p*u)^2+(A-b^2*((p+l)^2-p^2)-b*g)*u^2 -
    ((v-b*p*u)*(v+2*b*l*u-b*p*u)+A*u^2) =
    b*(-2*l*u*(v-b*p*u)-b*((p+l)^2-p^2)*u^2-g*u^2) := by
  ring

theorem energy {T : ℝ} (ht : 0 < T) (F Z K p w k : ℝ) :
    (K+2*T*p*w+T^2*p^2*Z)/T-(p^2+k^2)*F =
    K/T-k^2*F + p*w+p/2*(2*(w-(F-T*Z)*p)) := by
  field_simp
  ring

theorem derivative (T F Z w p : ℝ) :
    2*p*F - T*(2*w+2*T*p*Z) = 2*(F-T*Z)*p - 2*T*(T-1)*Z*p-2*T*w := by
  ring

theorem exterior (l p S w : ℝ) :
    -2*l*w+S*((p+l)^2-p^2) = -l*(2*(w-S*p))+S*l^2 := by
  ring

theorem flip (p w S : ℝ) :
    -2*(-2*p)*w+S*((p+(-2*p))^2-p^2) = 4*p*w := by
  ring

theorem peak {T F Z d : ℝ} (hr : F-Z=d) (hp : F=T*Z) :
    F-T^2*Z = -T*d := by
  linarith only [hp,congrArg (T * ·) hp,congrArg (T * ·) hr]

/-- Simplification at a peak using the angular parameters. -/
theorem cusp {T x L I : ℝ} (hx : 0 < 1+x) (hl : 0 < 1+L) (hi : 0 < I)
    (hT : T=(1+x)/(1+L)) (a y r : ℝ) :
    (T-1)*a^2*y*(1+r)/(I*(1+x)^2) =
       T*((T-1)*(1+L)/I)*a^2*y*(1+r)/(1+x)^3 := by
  rw [hT]
  field_simp

/-- The shape function after dividing the total slack by
its optimal value. -/
theorem shape {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    1+z ≤ x^(-z)+z*x ∧ (1+z=x^(-z)+z*x ↔ x=1) := by
  by_cases h : x = 1
  · simp [h]
  have a := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx h) hz
  have b := Real.add_one_le_exp (log x * (-z))
  rw [← Real.rpow_def_of_pos hx] at b
  have strict : 1+z < x^(-z)+z*x := by linarith only [a,b]
  exact ⟨strict.le,iff_of_false strict.ne h⟩

/-- A = (d K / z^z)^(1/(1+z)). -/
theorem amplitude {D z : ℝ} (hD : 0 < D) (hz : 0 < z) :
    let A := (D / z^z)^(1/(1+z))
    A*(z*A)^z = D := by
  dsimp
  have hp : 0 < D/z^z := by positivity
  have h : 0 < 1+z := by positivity
  have aux : ∀ u : ℝ, 0 < u → u^(1/(1+z))*(u^(1/(1+z)))^z = u := by
    intro u hu
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    convert Real.rpow_one u using 2
    field_simp
  rw [Real.mul_rpow hz.le (Real.rpow_nonneg hp.le _), mul_left_comm, aux _ hp,
    mul_div_cancel₀ D (by positivity : (z^z) ≠ 0)]

theorem optimum {z A D s : ℝ} (hz : 0 < z) (ha : 0 < A) (hs : 0 < s)
    (eq : A*(z*A)^z = D) :
    (1+z)*A ≤ D*s^(-z)+s ∧ ((1+z)*A = D*s^(-z)+s ↔ s=z*A) := by
  have p : 0 < z*A := by positivity
  have x := div_pos hs p
  have t := shape x hz
  have h : ((s/(z*A))^(-z)+z*(s/(z*A)))*A = D*s^(-z)+s := by
    rw [Real.div_rpow hs.le p.le, Real.rpow_neg p.le, div_inv_eq_mul, ← eq]
    field_simp
  rw [← h]
  refine ⟨mul_le_mul_of_nonneg_right t.1 ha.le,?_⟩
  have criterion := t.2.trans (div_eq_one_iff_eq p.ne')
  exact ⟨fun eq' => criterion.mp (mul_right_cancel₀ ha.ne' eq'),
    fun eq' => congrArg (· * A) (criterion.mpr eq')⟩

end Spectral.Paired
