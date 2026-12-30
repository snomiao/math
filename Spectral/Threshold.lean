import Spectral.Pruefer

/-! The angular slack at a pole, the variation cost on its limiting
profile, and the remaining allocation inequality for e = 1. -/
noncomputable section
open MeasureTheory Set
namespace Spectral.Threshold

theorem pole_factor {H d X Y b : ℝ} (hp : 0 < H) (hx : X < H)
    (det : (H-X)*(d*H-Y) = b^2) (p : ℝ) :
    1+d*p^2-(X+2*b*p+Y*p^2)/H = (H-X)/H*(1-b/(H-X)*p)^2 := by
  have hz := sub_pos.mpr hx
  field_simp
  linarith only [congrArg (· * p^2) det]

theorem regular_factor {H d X Y b : ℝ} (hp : 0 < H) (hy : Y < d*H)
    (det : (H-X)*(d*H-Y) = b^2) (p : ℝ) :
    1+d*p^2-(X+2*b*p+Y*p^2)/H = (d*H-Y)/H*(p-b/(d*H-Y))^2 := by
  have hz := sub_pos.mpr hy
  field_simp
  linarith only [det]

/-- Converting angular slack to a time bound and conversely. -/
theorem passage_length {s c g p : ℝ} (hc : 0 < c) (h : s = c*(1-g*p)^2) :
    1 ≤ 2*(s/c+g^2*p^2) ∧ g^2*p^2 ≤ 2*(1+s/c) := by
  rw [h,mul_div_cancel_left₀ _ hc.ne']
  constructor <;> linarith only [sq_nonneg (1-2*g*p), sq_nonneg (2-g*p)]

theorem wrong_sign {s c g p : ℝ} (hc : 0 < c)
    (h : s = c*(1-g*p)^2) (hz : g*p ≤ 0) :
    c*(1+g^2*p^2) ≤ s := by
  rw [h]
  exact mul_le_mul_of_nonneg_left (by linarith only [hz]) hc.le

/-- The two linear pieces of the distance to the admissible reciprocal
slopes. This estimate includes zero slopes. -/
theorem distance {p u v z r : ℝ} (hu : u*p ≤ 1) (hv : -1 ≤ v*p)
    (hr : 0 ≤ r) (hl : r ≤ u+z) (hh : r ≤ v-z) :
    r^2*p^2 ≤ (1+z*p)^2 := by
  rw [← mul_pow]
  rcases le_total 0 p with h|h
  · have cmp : r*p ≤ 1+z*p := by
      linarith only [hu,mul_le_mul_of_nonneg_right hl h]
    exact (sq_le_sq₀ (mul_nonneg hr h) ((mul_nonneg hr h).trans cmp)).mpr cmp
  · have cmp : -(r*p) ≤ 1+z*p := by
      linarith only [hv,mul_le_mul_of_nonpos_right hh h]
    have hp := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr h)
    rw [← neg_sq (r*p)]
    exact (sq_le_sq₀ hp (hp.trans cmp)).mpr cmp

/-- Integrate one linear branch. With R = u + k Z take d = k B,
and with R = v - k Z take d = -k B. Right derivatives allow jumps
of a bounded variation profile. -/
theorem branch {a b d : ℝ} {R p f : ℝ → ℝ}
    (hab : a ≤ b) (hd : d ≠ 0) (hc : ContinuousOn R (Icc a b))
    (der : ∀ x ∈ Ioo a b, HasDerivWithinAt R (d*(p x)^2) (Ioi x) x)
    (hi : IntegrableOn f (Icc a b))
    (cmp : ∀ x ∈ Ioo a b, (R x)^2*(p x)^2 ≤ f x) :
    (R b)^3/(3*d)-(R a)^3/(3*d) ≤ ∫ x in a..b, f x := by
  let F := fun t => (R t)^3/(3*d)
  have dc (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivWithinAt F ((R x)^2*(p x)^2) (Ioi x) x := by
    unfold F
    convert ((der x hx).pow 3).div_const (3*d) using 1
    norm_num
    field_simp
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    hab ((hc.pow 3).div_const (3*d)) dc hi cmp

theorem two_sides {u v D S B k c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hb : 0 < B) (hk : 0 < k) (hc : 0 < c)
    (variation : 2*(1/u+1/v) ≤ D)
    (slack : c*(u+v)^3/(12*B*k) ≤ S) :
    128*c ≤ 3*B*k*D^3*S := by
  have hD : 8 ≤ D*(u+v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right variation (by positivity : 0 ≤ u+v))
    field_simp
    linarith only [sq_nonneg (u-v)]
  have ho : 0 < D := lt_of_lt_of_le (by positivity) variation
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hD 3
  have h₂ := (div_le_iff₀ (by positivity : 0 < 12*B*k)).mp slack
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ D^3),
    mul_le_mul_of_nonneg_left h₁ hc.le]

/-- With fixed total budget, S times the cube of the remainder
is largest at one quarter of that budget. -/
theorem allocate {L S : ℝ} (h : 0 ≤ S) (hl : S ≤ L) :
    256*S*(L-S)^3 ≤ 27*L^4 ∧ (256*S*(L-S)^3 = 27*L^4 ↔ 4*S = L) := by
  have eq : 27*L^4-256*S*(L-S)^3 =
      (4*S-L)^2*((4*S-5*L)^2+2*L^2) := by ring
  have pos : 0 ≤ (4*S-L)^2*((4*S-5*L)^2+2*L^2) := by positivity
  constructor
  · linarith only [eq,pos]
  · constructor
    · intro he
      have hz : (4*S-L)^2*((4*S-5*L)^2+2*L^2) = 0 := by linarith only [eq,he]
      rcases mul_eq_zero.mp hz with h₁|h₁
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)
      · have e : L = 0 := by nlinarith only [h₁,sq_nonneg (4*S-5*L)]
        linarith only [h,hl,e]
    · intro e
      rw [← e]
      ring

end Spectral.Threshold
