import Spectral.CapPhase

/-! Algebra of the contact branch for a sup norm bound. The
existence and regularity arguments for the matched profiles, and
the interval enclosures for the two charts, are separate inputs. -/
noncomputable section
open Set Real Filter Topology
namespace Spectral.CapRatio

/-- Recover the sign of the contact from the integrated identities.
The strict inequality on the last factor holds in both limits. -/
theorem contact {d η l P M : ℝ}
    (lp : 0 < l) (ep : 0 < η) (low : 1+l < 2*M)
    (virial : l*(d+P) = 2*η*M) (mean : l*P ≤ η) :
    η < d := by
  apply lt_of_mul_lt_mul_left _ lp.le
  linarith only [virial,mean,mul_lt_mul_of_pos_left low ep]

/-- Put the remaining mean equation on a nonsingular scale and
identify the coefficient of x^7. -/
theorem regular {x l g H W I K s : ℝ}
    (hx : 0 < x) (hl : 0 < l) (hh : 0 < H)
    (length : W=x^2*H)
    (ground : s*H=l*x^4*g*H-l*x^2*I)
    (switch : s*H=l*x^5*K) :
    g*W=I+x^3*K ∧ s=l*x^7*K/W := by
  rw [length]
  constructor
  · apply mul_left_cancel₀ (show l*x^2 ≠ 0 by positivity)
    linarith only [ground,switch]
  field_simp
  linarith only [switch]

/-- Cubic at the zero-mean end. -/
def cubic (L : ℝ) := 2*L^3+5*L^2+2*L-2

theorem cubic_increasing : StrictMonoOn cubic (Ici 0) := by
  intro u hu v _ h
  change 0 ≤ u at hu
  have a : u^2 ≤ v^2 := by gcongr
  have b : u^3 ≤ v^3 := by gcongr
  unfold cubic
  linarith only [h,a,b]

theorem root_interval : ∃! L ∈ Ici 0, cubic L = 0 := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨x,hx,z⟩ := intermediate_value_Icc (a := (2/5:ℝ)) (b := 1/2)
    (by norm_num) cont.continuousOn (show (0:ℝ) ∈ Icc (cubic (2/5)) (cubic (1/2)) by
      norm_num [cubic])
  have hp : x ∈ Ici (0:ℝ) := by exact le_trans (by norm_num) hx.1
  refine ⟨x,⟨hp,z⟩,?_⟩
  intro y hy
  exact cubic_increasing.injOn hy.1 hp (hy.2.trans z.symm)

theorem root_bounds {L : ℝ} (hp : 0 ≤ L) (eq : cubic L = 0) :
    2/5 < L ∧ L < 1/2 := by
  constructor
  · by_contra! h
    have a := cubic_increasing.monotoneOn hp (show (2/5:ℝ) ∈ Ici 0 by norm_num) h
    rw [eq] at a
    norm_num [cubic] at a
  by_contra! h
  have a := cubic_increasing.monotoneOn (show (1/2:ℝ) ∈ Ici 0 by norm_num) hp h
  rw [eq] at a
  norm_num [cubic] at a

theorem eliminate {L V N l : ℝ} (lt : l < 1)
    (switch : V = (1-l)*(1+4*L/3+L^2/3))
    (ground : N = -l*(L^3/3+L*(L+1)+(L+1)^3/3))
    (upper : V-N = L^3/3+L*(L+1)+(L+1)^3/3) :
    cubic L = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr lt.ne')
  unfold cubic
  linarith only [switch,ground,upper]

theorem cancel {L : ℝ} (eq : cubic L = 0) :
    2*(1+L)^3-1=3*(1+4*L/3+L^2/3) := by
  unfold cubic at eq
  linarith only [eq]

/-- Signs of the two limiting switching polynomials. -/
def negative (L t : ℝ) := -(4*L+L^2)/3*t^2+4*t^3/3+t^4/3
def positive (L t : ℝ) :=
  (4*L^2+2*L^3)/3*t+(2+4*L/3+L^2/3)*t^2-4*(1+L)*t^3/3+t^4/3

theorem negative_sign {L t : ℝ} (ht : 0 < t) (h : t < L) : negative L t < 0 := by
  have hp : 0 < L := ht.trans h
  have z : 0 < (L-t)*(L+t+4)*t^2 := by have := sub_pos.mpr h; positivity
  unfold negative
  linarith only [z]

theorem positive_sign {L t : ℝ} (hp : 0 < L) (h : L ≤ 1/2)
    (ht : 0 < t) (le : t ≤ 1+L) : 0 < positive L t := by
  have b : 0 < 3-2*L-2*L^2 := by
    have a : L^2 ≤ (1/2:ℝ)^2 := by gcongr
    linarith only [a,h]
  have c : 0 ≤ (1+L-t)*(3*(1+L)-t) :=
    mul_nonneg (by linarith) (by linarith)
  have d : 0 < (3-2*L-2*L^2+(1+L-t)*(3*(1+L)-t))*t^2 :=
    mul_pos (add_pos_of_pos_of_nonneg b c) (by positivity)
  unfold positive
  linarith only [d,show 0 < (4*L^2+2*L^3)*t by positivity]

/-- Differentiate the contact length and its second moment
using the terminal angle. The four derivatives are M,K,L,H. -/
theorem derivative_cancel {m k h M K L H E : ℝ}
    (join' : H=L+m*K+k*M)
    (angle : E*H=m*K-k*M+(m^2-k^2)*L)
    (norm : E=m^2+k^2+2*(h^2-(m*k)^2)) :
    2*k*M+(1-m^2+k^2)*L+(m^2+k^2+2*(h^2-(m*k)^2)-1)*H=0 := by
  rw [← norm]
  linarith only [angle,join']

/-- Positivity of the scale derivative. The angular interval
checks give both velocity signs, including when length decreases. -/
theorem growth {d H I d' H' : ℝ}
    (hd : 0 < d) (hh : 0 < H) (hi : 0 ≤ I)
    (slope : 0 < d') (speed : 0 < d'*H+d*H') (gain : I < d^2*H) :
    0 < 2*d*d'*H^2+(d^2*H+I)*H' := by
  rcases le_total 0 H' with h|h
  · positivity
  linarith only [mul_pos (mul_pos hd hh) speed,
    mul_le_mul_of_nonpos_right gain.le h]

/-- The terms proportional to H' cancel from the normalized mean. -/
theorem mean_speed {R H I d dR dH dI : ℝ} (hr : 0 < R) (hh : 0 < H)
    (pos : 0 < dR) (hi : 0 ≤ I)
    (eq : 2*R^2=H*(d^2*H+I)) (energy : dI= -d^2*dH) :
    0 < dR/H^2-2*R*dH/H^3-dI/(R*H)+I*(dR*H+R*dH)/(R*H)^2 := by
  have id : dR/H^2-2*R*dH/H^3-dI/(R*H)+I*(dR*H+R*dH)/(R*H)^2 =
      (1/H^2+I/(R^2*H))*dR := by
    rw [energy]
    field_simp
    linarith only [congrArg (dH*R * ·) eq]
  rw [id]
  positivity

/-- Signs after differentiating the integral equation for j at
the small-mean end. Variables l and y denote λ and y². -/
theorem parameter_signs {j l y : ℝ} (hj : 0 ≤ j)
    (h : l < 1) (hy : 0 < y) :
    0 < 2*(1+j+(1-l)*y)-(j-l*y) ∧
    0 < 2*y*(1+j+(1-l)*y)-y*(j-l*y) := by
  have a : 0 < 2*(1+j+(1-l)*y)-(j-l*y) := by
    linarith only [hj,mul_lt_mul_of_pos_right h hy,hy]
  exact ⟨a,by linarith only [mul_pos hy a]⟩

theorem junction {Y A σ : ℝ} (hy : 2/3 < Y) (ha : 0 < A)
    (ground : 1=A*σ+A^2/12) (eq : σ/A+1/6=Y/4) :
    σ=(Y/4-1/6)/√(Y/4-1/12) := by
  have hp : 0 < Y/4-1/12 := by linarith
  have e : σ = A*(Y/4-1/6) := by
    field_simp at eq
    linarith only [eq]
  have sq : (A*√(Y/4-1/12))^2 = 1 := by
    rw [mul_pow,Real.sq_sqrt hp.le]
    linarith only [ground,congrArg (A * ·) e]
  have v : A*√(Y/4-1/12)=1 := by
    rcases sq_eq_one_iff.mp sq with z|z
    · exact z
    linarith only [z,show 0 < A*√(Y/4-1/12) by positivity]
  rw [e,eq_div_iff (Real.sqrt_pos_of_pos hp).ne']
  linarith only [congrArg ((Y/4-1/6) * ·) v]

/-- The sign of the next term in the small-mean law. -/
def second (L l g : ℝ) : ℝ :=
  ((1+l)*(254*L^2+852*L+612)+l*g*(4998-882*L-651*L^2))/3024

theorem second_pos {L l g : ℝ} (hp : 0 ≤ L) (eq : cubic L = 0)
    (hl : 0 < l) (hg : 0 < g) : 0 < second L l g := by
  have b := (root_bounds hp eq).2.le
  have sq : L^2 ≤ (1/2:ℝ)^2 := by gcongr
  have c : 0 < 4998-882*L-651*L^2 := by linarith only [sq,b]
  unfold second
  positivity

/-- Reduced switch, terminal and integral coefficients of order
two after polynomial integration on the two saturated intervals. -/
def sw (x l g : ℝ) : ℝ :=
  -(180*g*l-77*x^2*l+18*x^2-230*x*l+20*x-178*l-28)/180

def last (x l g : ℝ) : ℝ :=
  -(180*g*x*l+90*g*l-5*x^2*l+35*x^2-30*x*l+30*x-28*l-38)/90

def tail (x l g : ℝ) : ℝ :=
  (15120*g*x^2*l-35280*g*l+9573*x^2*l-23047*x^2+30894*x*l-67386*x+
   25206*l-54594)/15120

def radius (x : ℝ) : ℝ := (x+1)*(x+3)/3
def mass (x : ℝ) : ℝ := (115*x^2+210*x+122)/180

set_option maxHeartbeats 800000 in
/-- Eliminate the two unknown second coefficients. The expressions
sw, last and tail are inputs from the integrated polynomials. -/
theorem correction {x l g u w : ℝ} (c : cubic x = 0)
    (a : w-(4+2*x)/3*u = sw x l g)
    (b : w-2*(x+1)^2*u = -last x l g) :
    4*radius x*(tail x l g+(3*x^2+18*x+14)/6*u+
      (2*x-1)*(2*x+3)/3*w+second x l g) =
      5*mass x*(w-(2-l)*(radius x)^2-g*l*radius x) := by
  unfold cubic at c
  unfold sw at a
  unfold last at b
  unfold radius mass tail second
  linear_combination
    (-(17*x^2+22*x-2)/4) * a +
    (-(13*x^2+54*x+62)/18) * b +
    ((6840*g*x*l+10620*g*l-1150*x^3*l+2300*x^3-8425*x^2*l+
      16850*x^2-23770*x*l-2520*x*u+5760*x*w+36460*x-18322*l-
      10080*u+14400*w+17248)/6480) * c

theorem correction_negative {x l g K R : ℝ} (hp : 0 ≤ x) (eq : cubic x = 0)
    (hl : 0 < l) (hg : 0 < g)
    (eliminated : 4*radius x*(K+second x l g) = 5*mass x*R) :
    K-5*mass x/(4*radius x)*R < 0 := by
  have hr : 0 < radius x := by unfold radius; positivity
  have h : K-5*mass x/(4*radius x)*R = -second x l g := by
    field_simp
    linarith only [eliminated]
  rw [h]
  exact neg_neg_of_pos (second_pos hp eq hl hg)

/-- Local primitive calculation for the ramp at the other end of
the range of exponents. Put d = h^(1/3), q = b*d. -/
def primitive (h y : ℝ) : ℝ :=
  -3/(2*y^2)+6*h/y+3*y^2/2

theorem ramp_factor {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (eq : 2*d^3*b^3=b^4+1) :
    -4/3*(primitive (d^3) d-primitive (d^3) (1/b)) =
      2*(b*d-1)^2*(cubic (b*d-1))/(b^2*(b*d)^2) := by
  unfold primitive cubic
  field_simp
  linear_combination (12*(b^2*d^2-1)) * eq

theorem ramp_sign {L b d : ℝ} (hp : 0 ≤ L) (eq : cubic L = 0)
    (hd : 0 < d) (hb : 0 < b) (lower : 1 < b*d) (join : 2*d^3*b^3=b^4+1) :
    (-4/3*(primitive (d^3) d-primitive (d^3) (1/b)) < 0 ↔ b*d < 1+L) ∧
    (0 < -4/3*(primitive (d^3) d-primitive (d^3) (1/b)) ↔ 1+L < b*d) := by
  rw [ramp_factor hd hb join]
  have a : b*d-1 ∈ Ici (0:ℝ) := sub_nonneg.mpr lower.le
  have s : 0 < 2*(b*d-1)^2 := by have := sub_pos.mpr lower; positivity
  have t : 0 < b^2*(b*d)^2 := by positivity
  have neg (x : ℝ) : 2*(b*d-1)^2*x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ s (b := x) (c := 0))
  rw [div_lt_iff₀ t,zero_mul,neg,
    div_pos_iff_of_pos_right t,mul_pos_iff_of_pos_left s]
  constructor
  · rw [← eq, cubic_increasing.lt_iff_lt a hp]
    constructor <;> intro h <;> linarith only [h]
  rw [← eq, cubic_increasing.lt_iff_lt hp a]
  constructor <;> intro h <;> linarith only [h]

/-- The change from the two affine pieces to the inverse cube
is determined by the two monotonicity intervals of t+t^(-3). -/
def height (t : ℝ) := t+1/t^3

theorem falling {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (cap : y^4 ≤ 3) :
    height y ≤ height x := by
  have hy := hx.trans_le h
  have a : x*y^3 ≤ 3 := by
    calc
      x*y^3 ≤ y*y^3 := by gcongr
      _ = y^4 := by ring
      _ ≤ 3 := cap
  have b : x^3*y^3 ≤ x^2+x*y+y^2 := by
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x),
      mul_le_mul_of_nonneg_left h hx.le,pow_le_pow_left₀ hx.le h 2]
  unfold height
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)]

theorem rising {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (cap : 3 ≤ x^4) :
    height x ≤ height y := by
  have hy := hx.trans_le h
  have a : 3 ≤ x^3*y := by
    calc
      3 ≤ x^4 := cap
      _ = x^3*x := by ring
      _ ≤ x^3*y := by gcongr
  have b : x^2+x*y+y^2 ≤ x^3*y^3 := by
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg y),
      mul_le_mul_of_nonneg_right h hy.le,pow_le_pow_left₀ hx.le h 2]
  unfold height
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)]

def loss (t u : ℝ) := (u^(-(1:ℝ)/3)-t)^2

theorem target {t : ℝ} (ht : 0 < t) : (1/t^3)^(-(1:ℝ)/3) = t := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast t 3,
    ← Real.rpow_mul ht.le]
  norm_num
  rw [Real.rpow_neg_one,inv_inv]

/-- Comparison before the first crossing, also covering the case
when there is no crossing before the minimum of height. -/
theorem before {t u a : ℝ} (ht : 0 < t) (hu : 0 < u)
    (le : t ≤ a) (ha : a^4 ≤ 3) (origin : u ≤ t)
    (left : u ≤ height a-t) : loss t (min t (height a-t)) ≤ loss t u := by
  let z := min t (height a-t)
  have uz : u ≤ z := le_min origin left
  have zt : z ≤ 1/t^3 := by
    have h := falling ht le ha
    unfold height at h
    exact (min_le_right _ _).trans (by unfold height; linarith only [h])
  have p := Real.rpow_le_rpow_of_nonpos (hu.trans_le uz) zt
    (by norm_num : -(1:ℝ)/3 ≤ 0)
  rw [target ht] at p
  apply pow_le_pow_left₀ (sub_nonneg.mpr p)
  exact sub_le_sub (Real.rpow_le_rpow_of_nonpos hu uz (by norm_num)) le_rfl

/-- Comparison from the first crossing to the start of the tail. -/
theorem between {a b t u : ℝ} (ha : 0 < a) (at' : a ≤ t) (tb : t ≤ b)
    (join : height a = height b) (right : height a-t ≤ u) :
    loss t (height a-t) ≤ loss t u := by
  have ht := ha.trans_le at'
  have h : height t ≤ height a := by
    rcases le_total (t^4) 3 with low|high
    · exact falling ha at' low
    rw [join]
    exact rising ht tb high
  have hcut : 1/t^3 ≤ height a-t := by
    change t+1/t^3 ≤ _ at h
    linarith only [h]
  have hp : 0 < 1/t^3 := by positivity
  have p := Real.rpow_le_rpow_of_nonpos hp hcut (by norm_num : -(1:ℝ)/3 ≤ 0)
  rw [target ht] at p
  unfold loss
  rw [← neg_sq,← neg_sq (u^(-(1:ℝ)/3)-t),neg_sub,neg_sub]
  apply pow_le_pow_left₀ (sub_nonneg.mpr p)
  exact sub_le_sub le_rfl (Real.rpow_le_rpow_of_nonpos (hp.trans_le hcut) right
    (by norm_num))

theorem beyond {t u : ℝ} (ht : 0 < t) : loss t (1/t^3) ≤ loss t u := by
  unfold loss
  rw [target ht,sub_self]
  simpa using sq_nonneg (u^(-(1:ℝ)/3)-t)

end Spectral.CapRatio
