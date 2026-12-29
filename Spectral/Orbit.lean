import Spectral.Cusp

/-! Algebraic identities for the common periodic and antiperiodic
ratio equations. Variables Z and t denote the squared radius and
its affine normalization, respectively. -/
noncomputable section
namespace Spectral.Orbit

def radial (r y t : ℝ) := t*(1+y-t)*(r+t)/(1-t)

def turnSq (r y v : ℝ) := v*(1+v+y)*(r-v)/(1+v)

theorem partial_fractions {r y t : ℝ} (ht : t < 1) :
    radial r y t = t^2+(r-y)*t-y*(1+r)+y*(1+r)/(1-t) := by
  unfold radial
  have he : 0 < 1-t := sub_pos.mpr ht
  field_simp
  ring

theorem turn_identity (r y v : ℝ) : turnSq r y v = -radial r y (-v) := by
  unfold turnSq radial
  rw [sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem radial_derivative {r y t : ℝ} (ht : t < 1) :
    HasDerivAt (radial r y) (2*t+(r-y)+y*(1+r)/(1-t)^2) t := by
  let g := fun s : ℝ => s^2 + (r-y)*s - y*(1+r) + y*(1+r)/(1-s)
  have hg : radial r y =ᶠ[nhds t] g := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact partial_fractions hs
  have he : 0 < 1-t := sub_pos.mpr ht
  apply HasDerivAt.congr_of_eventuallyEq _ hg
  have h := ((((hasDerivAt_id' t).pow 2).add
      ((hasDerivAt_id' t).const_mul (r-y))).sub_const (y*(1+r))).add
      ((hasDerivAt_const t (y*(1+r))).div ((hasDerivAt_id' t).const_sub 1) he.ne')
  convert h using 1
  norm_num

/-- The potential in the interior of each arc depends on the angle
parameter through a single factor. -/
theorem common_profile {r y t v : ℝ} (ht : t < 1) (ht' : 0 ≤ t) (hv : 0 < v) :
    (1+v)*(1+(radial r y t+turnSq r y v-deriv (radial r y) t * (v+t))/(v+t)^2) =
      -y*(1+r)/(1-t)^2 := by
  rw [turn_identity, partial_fractions ht, partial_fractions (show -v < 1 by linarith),
    (radial_derivative ht).deriv, sub_neg_eq_add]
  have h : 0 < 1-t := sub_pos.mpr ht
  field_simp
  ring

/-- The potentially singular part cancels in the difference of the
two logarithmic derivatives at the peak. -/
theorem regular_difference {r v t : ℝ} (hv : 0 < v) (hr : 0 < r) (ht : 0 ≤ t) (dt : ℝ) :
    (1+v)*(dt/(2*(v+t))) - (1+r)*(dt/(2*(r+t))) =
      (r-v)*(1-t)*dt/(2*(v+t)*(r+t)) := by
  field_simp
  ring

theorem conservation {Z D T A R S H e f v : ℝ}
    (hD : 0 < D) (hZ : 0 < Z)
    (h : H = (D-(T-1)*Z)/(D+Z)*v^2+e/Z+A*Z-T*f/(Z+D))
    (he : R = v^2+e/Z) (hf : S = Z/(D+Z)*v^2+f/(D+Z)) :
    R - T*S + A*Z = H := by
  rw [h,he,hf]
  field_simp
  ring

theorem turning_polynomial {a d l h b z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    let e := a*l*h*b/d
    let f := a*(d+l)*(h+d)*(b-d)/d
    let K := a*(d+l+h-b)
    z*(z+d)*(K+f/(z+d)-a*z-e/z) = a*(z-l)*(h-z)*(z+b) := by
  dsimp
  field_simp
  ring

theorem contact_sign {l d b : ℝ} (hd : 0 < d) (hl : l < 1) (hb : d ≤ b) :
    l*b/d-1-(d+l)*(1+d)*(b-d)/d/(1+d)^2 < 0 := by
  have e : l*b/d-1-(d+l)*(1+d)*(b-d)/d/(1+d)^2 = (l-1)*(b+1)/(1+d) := by
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    (by positivity)

end Spectral.Orbit
