import Spectral.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra and comparison for the two-ended Robin construction.
All signed slopes use the outward coordinate for the end in question. -/

noncomputable section
open MeasureTheory Set
namespace Spectral.RobinPair

theorem free {u v c h k : ℝ} (hu : u^2-v^2 = 1) (hc : c^2-h^2 = 1) :
    let U := c*u+h*k*v
    let V := c*v+h*k*u
    let P := h*u+c*k*v
    let Q := h*v+c*k*u
    V^2-U^2 = -1+(k^2-1)*h^2 ∧ U*Q-V*P = k ∧ V*Q-U*P = (k^2-1)*h*c := by
  have a : (c^2-h^2)*(u^2-v^2) = 1 := by rw [hu,hc,one_mul]
  dsimp
  constructor
  · linarith only [a, congrArg (fun x => x*((k^2-1)*h^2)) hu]
  constructor
  · linarith only [congrArg (fun x => x*k) a]
  · linarith only [congrArg (fun x => x*((k^2-1)*h*c)) hu]

theorem match_end {U V P Q T e k : ℝ} (hu : 0 < U) (hv : 0 < V)
    (ht : 1 < T) (det : U*Q-V*P = k)
    (cut : V*(P+e*U) = k/(T-1)) :
    e+P/U = k/((T-1)*U*V) ∧ e+Q/V = T*(e+P/U) := by
  have ht0 : 0 < T-1 := by linarith
  rw [eq_div_iff ht0.ne'] at cut
  constructor
  · field_simp
    linarith only [cut]
  · field_simp
    linarith only [cut,det]

theorem peak_slope {U V P Q T : ℝ} (hu : 0 < U) (hq : 0 < Q) (ht : 0 < T)
    (hp : 0 ≤ P) (hf : U*P < V*Q) (hm : T*V*P ≤ U*Q) :
    T*P^2 < Q^2 := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simpa using sq_pos_of_pos hq
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [mul_lt_mul_of_pos_right hf (mul_pos ht h), mul_le_mul_of_nonneg_right hm hq.le]

/-- Positivity of the angular derivative at a matched end.
s is the positive square root of T, and B,D,x,z are the angular
quantities in the formula for the derivative. -/
theorem crossing {r s B D x z m : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < D)
    (hx : z ≤ x) (hz : 0 ≤ z) (hm : 0 ≤ m) (hu : m ≤ 1)
    (hbd : B*D < s) (hb : B*(x+z) ≤ 1) :
    0 < (1-B*z)*(1/r+s^2*r) - B*D*m*(1-B*x) := by
  have h0 : 0 < 1/r+s^2*r := by positivity
  rcases le_total B 0 with h|h
  · have hn := mul_nonpos_of_nonpos_of_nonneg h hz
    have hn' := mul_nonpos_of_nonpos_of_nonneg h (hz.trans hx)
    have q := mul_pos (show 0 < 1-B*z by linarith) h0
    apply sub_pos.mpr
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hd.le) hm)
        (by linarith)) q
  have h1 : 2*s ≤ 1/r+s^2*r := by
    apply le_of_mul_le_mul_left _ hr
    field_simp
    nlinarith [sq_nonneg (s*r-1)]
  have ha : 1/2 ≤ 1-B*z := by
    linarith only [hb,mul_le_mul_of_nonneg_left hx h]
  have hl : s ≤ (1-B*z)*(1/r+s^2*r) := by
    linarith only [mul_le_mul ha h1 (by positivity) (by linarith)]
  have h2 := mul_le_of_le_one_right (mul_nonneg h hd.le) hu
  have h3 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg h hd.le) hm)
    (sub_le_self 1 (mul_nonneg h (hz.trans hx)))
  linarith only [hl,h2,h3,hbd]

private theorem slope {x y X Y : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) (hxy : x ≤ y)
    (h : Y^2-y^2 ≤ X^2-x^2) : Y-X ≤ y-x := by
  have h1 := mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hxy)
  have h2 : 0 ≤ X+(y-x) := by linarith
  have h3 : Y^2 ≤ (X+(y-x))^2 := by linarith
  nlinarith only [h2,h3]

/-- The running-minimum construction gives a 1-Lipschitz
exterior profile, even at contacts and at zero. -/
theorem envelope {L : ℝ} {g h : ℝ → ℝ}
    (major : ∀ x ∈ Icc 0 L, x ≤ h x)
    (lip : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → g y-g x ≤ y-x)
    (pos : ∀ x ∈ Icc 0 L, 0 ≤ g x)
    (bound : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc x L, h x^2-x^2 ≤ max 0 (g y^2-y^2))
    (hit : ∀ x ∈ Icc 0 L, ∃ y ∈ Icc x L, h x^2-x^2 = max 0 (g y^2-y^2))
    {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
    h x ≤ h y ∧ h y-h x ≤ y-x := by
  constructor
  · obtain ⟨r,hr,e⟩ := hit y hy
    have g1 := bound x hx r ⟨hxy.trans hr.1,hr.2⟩
    rw [← e] at g1
    nlinarith only [g1, pow_le_pow_left₀ hx.1 hxy 2, hy.1.trans (major y hy)]
  obtain ⟨r,hr,e⟩ := hit x hx
  rcases le_total y r with k|k
  · exact slope hx.1 (major x hx) hxy ((bound y hy r ⟨k,hr.2⟩).trans e.ge)
  have g1 := slope hx.1 (major x hx) hr.1
    ((le_max_right 0 (g r^2-r^2)).trans e.ge)
  have g2 := bound y hy y ⟨le_rfl,hy.2⟩
  have g3 := lip r ⟨hx.1.trans hr.1,hr.2⟩ y hy k
  rcases max_choice (0:ℝ) (g y^2-y^2) with he|he
  · rw [he] at g2
    have h0 : h y ≤ y := by nlinarith only [g2,hy.1]
    linarith only [h0,major x hx]
  · rw [he] at g2
    have h0 : h y ≤ g y := by nlinarith only [g2,pos y hy]
    linarith only [h0,g3,g1]

theorem envelope_range {L T M : ℝ} (ht : 1 < T) {g h : ℝ → ℝ}
    (curve : ∀ x ∈ Icc 0 L, -1 ≤ T*x^2-g x^2 ∧ T*x^2-g x^2 ≤ M)
    (bound : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc x L, h x^2-x^2 ≤ max 0 (g y^2-y^2))
    (hit : ∀ x ∈ Icc 0 L, ∃ y ∈ Icc x L, h x^2-x^2 = max 0 (g y^2-y^2))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    -1 ≤ T*x^2-h x^2 ∧ T*x^2-h x^2 ≤ M := by
  constructor
  · have b := bound x hx x ⟨le_rfl,hx.2⟩
    rcases max_choice (0:ℝ) (g x^2-x^2) with e|e
    · rw [e] at b
      linarith only [b,mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg x)]
    · rw [e] at b
      linarith only [b,(curve x hx).1]
  obtain ⟨y,hy,e⟩ := hit x hx
  have h0 := (le_max_right 0 (g y^2-y^2)).trans e.ge
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hy.1 2)
    (sub_nonneg.mpr ht.le)
  linarith only [h0,h1,(curve y ⟨hx.1.trans hy.1,hy.2⟩).2]

/-- From the two spectral tests, an interior traversal and two
exterior costs to the support inequality, with a strict margin. -/
theorem support {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q f : X → ℝ} {T M J : ℝ}
    (u : Integrable (fun x => q x^2) μ) (v : Integrable (fun x => q x^2) ν)
    (u' : Integrable (fun x => f x^2) μ) (v' : Integrable (fun x => f x^2) ν)
    (curve : ∀ x, -1 ≤ T*q x^2-f x^2 ∧ T*q x^2-f x^2 ≤ M)
    {E F margin L R : ℝ}
    (upper : E+margin ≤ T*((∫ x, q x^2 ∂μ)-(∫ x, q x^2 ∂ν)))
    (lower : (∫ x, f x^2 ∂μ)-(∫ x, f x^2 ∂ν) ≤ F)
    {a b : ℝ} {h p D A V : ℝ → ℝ}
    (hab : a ≤ b) (hc : ContinuousOn h (Icc a b)) (cd : Continuous D)
    (diff : ∀ x ∈ Ioo a b, HasDerivWithinAt h (p x) (Ioi x) x)
    (hi : IntervalIntegrable (fun x => D (h x)*p x) volume a b)
    (he : IntervalIntegrable (fun x => A x*(p x)^2+V x) volume a b)
    (ha : ∀ x ∈ Icc a b, 0 ≤ A x) (hv : ∀ x ∈ Icc a b, 0 ≤ V x)
    (hd : ∀ x ∈ Icc a b, D (h x)^2 = A x*V x)
    (tails : (∫ x in a..b, A x*(p x)^2+V x)+L+R ≤ E-F+J) :
    2*|∫ t in h a..h b, D t|+L+R-J+margin ≤ M*μ.real univ + ν.real univ := by
  have up := integral_mono ((u.const_mul T).sub u') (integrable_const M)
    (fun x => (curve x).2)
  have low := integral_mono (integrable_const (-1 : ℝ)) ((v.const_mul T).sub v')
    (fun x => (curve x).1)
  simp only [Pi.sub_apply] at up low
  rw [integral_sub (u.const_mul T) u', integral_const_mul, integral_const, smul_eq_mul] at up
  rw [integral_sub (v.const_mul T) v', integral_const_mul, integral_const, smul_eq_mul] at low
  have h0 := Spectral.Calibration.passage hab hc cd diff hi he ha hv hd
  linarith only [up,low,upper,lower,h0,tails]

end Spectral.RobinPair
