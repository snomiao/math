import Spectral.Pruefer
import Mathlib.Topology.Order.IntermediateValue

/-! Optimization of the fourth-order coefficient for the two critical
frequencies. The sign estimates on the coefficients are hypotheses.
The cubic case includes an exact deficit against any competing ratio
of amplitudes. -/
noncomputable section
open Set
namespace Spectral.ModeMix

theorem eliminate {d : ℝ} (hd : 0 < d) (b x : ℝ) :
    b^2/(2*d)-(2*b*x-2*d*x^2) = 2*d*(x-b/(2*d))^2 := by
  field_simp
  ring

def fourth (a b c t : ℝ) := a*t^2+b*(1-t)^2+c*t*(1-t)

variable {a b c A B h r : ℝ}

/-- The term s*t includes changes of the background of order ρ². -/
theorem share {s : ℝ} (ha : 0 < c-2*a-s) (hb : 0 < c-2*b+s) :
    ∃ t ∈ Ioo (0:ℝ) 1, t = (c-2*b+s)/(2*(c-a-b)) ∧
    ∀ x : ℝ, fourth a b c t+s*t-(fourth a b c x+s*x) = (c-a-b)*(x-t)^2 := by
  have hp : 0 < 2*(c-a-b) := by linarith only [ha,hb]
  let t := (c-2*b+s)/(2*(c-a-b))
  have station : t*(2*(c-a-b)) = c-2*b+s := div_mul_cancel₀ _ hp.ne'
  have ht : t < 1 := (div_lt_iff₀ hp).mpr (by linarith only [ha])
  refine ⟨t,⟨div_pos hb hp,ht⟩,rfl,?_⟩
  intro x
  unfold fourth
  linarith only [congrArg (· * (x-t)) station]

def cubic (A B h r : ℝ) := -h*r^3-2*A*r^2+3*h*r+2*B

theorem cubic_drop (ha : 0 < A) (hb : 0 < B) (hh : 0 ≤ h)
    {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    x*cubic A B h y < y*cubic A B h x := by
  have yp := hx.trans hy
  have e := sub_pos.mpr hy
  rw [← sub_pos,show y*cubic A B h x-x*cubic A B h y =
      (y-x)*(h*x*y*(x+y)+2*A*x*y+2*B) by unfold cubic; ring]
  positivity

theorem root (ha : 0 < A) (hb : 0 < B) (hh : 0 ≤ h) :
    ∃! r ∈ Ioi 0, cubic A B h r = 0 := by
  let R := 2+B/A
  have hR : 2 ≤ R := le_add_of_nonneg_right (div_pos hb ha).le
  have hR' : 0 < R := by linarith only [hR]
  have hi : A*(R-2) = B := by unfold R; field_simp; ring
  have hi' : 0 ≤ R^2-(R-2) := by nlinarith only [sq_nonneg (R-1/2)]
  have pos : 0 < cubic A B h 0 := by unfold cubic; linarith only [hb]
  have neg : cubic A B h R ≤ 0 := by
    unfold cubic
    have v : 0 ≤ R^2-3 := by nlinarith
    linarith only [hi,mul_nonneg ha.le hi',mul_nonneg (mul_nonneg hh hR'.le) v]
  have cont : Continuous (cubic A B h) := by unfold cubic; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' hR'.le cont.continuousOn
    (show (0:ℝ) ∈ Icc (cubic A B h R) (cubic A B h 0) from ⟨neg,pos.le⟩)
  have hr' : 0 < r := hr.1.lt_of_ne (by intro z; subst r; exact pos.ne e.symm)
  refine ⟨r,⟨hr',e⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y r with l|l|l
  · have u := cubic_drop ha hb hh hy.1 l
    simp only [e,hy.2,mul_zero,lt_self_iff_false] at u
  · exact l
  · have u := cubic_drop ha hb hh hr' l
    simp only [e,hy.2,mul_zero,lt_self_iff_false] at u

def numerator (a b c h x : ℝ) := a*x^4+h*x^3+c*x^2+b

def score (a b c h x : ℝ) := numerator a b c h x/(1+x^2)^2

set_option maxHeartbeats 800000 in
theorem defect (e : cubic (c-2*a) (c-2*b) h r = 0) (x : ℝ) :
    4*r*(numerator a b c h r*(1+x^2)^2-numerator a b c h x*(1+r^2)^2) =
    (1+r^2)*(x-r)^2*((2*(c-2*a)+3*h*r)*x^2*r+(2*(c-2*b)+h*r)*(r+2*x)) := by
  unfold cubic at e
  unfold numerator
  linarith only [congrArg (· * ((x-r)*(3*r^2*x^2+r^2+r*x^3+r*x+2*x^2))) e]

theorem maximum (ha : 0 < c-2*a) (hb : 0 < c-2*b) (hh : 0 ≤ h)
    (hr : 0 < r) (e : cubic (c-2*a) (c-2*b) h r = 0) :
    a < score a b c h r ∧
    ∀ x : ℝ, 0 ≤ x → x ≠ r → score a b c h x < score a b c h r := by
  constructor
  · unfold score numerator
    refine (lt_div_iff₀ (by positivity)).mpr ?_
    have u : 0 < (2*(c-2*a)+3*h*r)*(1+r^2) := by positivity
    unfold cubic at e
    linarith only [u,e]
  · intro x hx ne
    unfold score
    rw [div_lt_div_iff₀ (by positivity) (by positivity),← sub_pos]
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*r by positivity)
    rw [defect e]
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    positivity

/-- The two-phase test of a nonzero resonant coefficient. -/
theorem phase {u v : ℝ} (hu : 0 < u) (hv : v < 1) :
    u*v < u := by
  simpa only [mul_one] using mul_lt_mul_of_pos_left hv hu

/-- At the coexistence value of the detuning, the fourth-order loss
is a square times the share u². The moduli u and v are normalized. -/
theorem coexist {J u v : ℝ} (norm : u^2+v^2 = 1)
    (critical : h^2 = 4*J*(J+c-a-b)) :
    4*J*(b-(fourth a b c (u^2)+h*u^3*v-(c-2*b+J)*u^2)) =
      u^2*(2*J*v-h*u)^2 := by
  unfold fourth
  linarith only [congrArg (· * u^4) critical,congrArg (· * (4*J^2*u^2)) norm]

theorem jump {J u v : ℝ} (hj : 0 < J)
    (norm : u^2+v^2 = 1) (eq : 2*J*v = h*u) :
    u^2 = 4*J^2/(4*J^2+h^2) := by
  apply (eq_div_iff (by positivity)).mpr
  linarith only [congrArg (· ^2) eq, congrArg (· * (4*J^2)) norm]

/-- Positivity of the leading coefficient in the recurrence after
the change of signs. At an intermediate degree write R for the
sum of the nonlinear terms of the logarithm. -/
theorem logarithm {V W R d : ℝ} (hd : 0 < d) (hd' : d < 1) (hr : 0 < R)
    (e : V = W+R) (f : W = d*V) : 0 < V ∧ 0 < W := by
  have a : 0 < (1-d)*V := by linarith only [hr,e,f]
  have v := pos_of_mul_pos_right a (sub_pos.mpr hd').le
  exact ⟨v,f.symm ▸ mul_pos hd v⟩

end Spectral.ModeMix
