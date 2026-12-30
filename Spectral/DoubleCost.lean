import Spectral.AtomicCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The cost of the ground primitive on a periodic contact. We work
in the rescaled length variable. Bounds on the angular increment
and the two length elements enter explicitly. -/
noncomputable section
open Real Set MeasureTheory
namespace Spectral.DoubleCost

def c : ℝ := 5/8

theorem j_bound (x : ℝ) : sinh x*cosh x+x ≤ 2*c*cosh x^2 := by
  have he : (9:ℝ) < exp (5/2) := by
    have h : (9:ℝ)^2 < exp (5/2)^2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have e : (2.7:ℝ)^5 < exp 1^5 := by
        gcongr
        linarith only [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at e
      norm_num at e
      linarith only [e]
    exact lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le h
  have hl := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<9)).mpr he
  have b := Real.add_one_le_exp (2*x-Real.log 9)
  have a := Real.add_one_le_exp (Real.log 9-2*x)
  rw [exp_sub,Real.exp_log (by norm_num : (0:ℝ)<9),two_mul,exp_add] at b a
  have hp := exp_pos x
  rw [sinh_eq,cosh_eq,exp_neg]
  unfold c
  field_simp at a b ⊢
  linarith only [a,mul_le_mul_of_nonneg_right b (sq_nonneg (exp x)),mul_lt_mul_of_pos_right hl (sq_pos_of_pos hp)]

def K (s : ℝ) := c*(c+s)^2+((c+s)^3-c^3)/3

theorem K_bound {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (e : s ≤ 11/7*v) :
    K s ≤ 1/4*(1-v)+13/2*v := by
  have hc : 0 ≤ c := by norm_num [c]
  have h : K s ≤ K (11/7*v) := by
    unfold K
    gcongr
  apply h.trans
  have h₂ := mul_nonneg hv (sub_nonneg.mpr hv')
  have h₃ := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv')
  norm_num [K,c]
  linarith only [hv,h₂,h₃]

def W (θ : ℝ) := 1/(1-θ)+2/θ
def W₂ (θ : ℝ) := 1/(1-θ)+4/θ

theorem W₂_min {θ : ℝ} (h : 0 < θ) (u : θ < 1) : 9 ≤ W₂ θ := by
  have n := sub_pos.mpr u
  unfold W₂
  field_simp
  nlinarith only [sq_nonneg (3*θ-2)]

theorem D_bound {θ D R : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hr : 0 < R) (hd : 5/2 ≤ D ∨ (2.2:ℝ)^2/(R+2)+θ*R ≤ D) :
    (θ ≤ 1/2 → 29/10*√θ < D) ∧ (1/2 ≤ θ → 2 < D) := by
  have h := Real.sq_sqrt ht.le
  have nn := Real.sqrt_nonneg θ
  rcases hd with d|d
  · constructor
    · intro l
      have : √θ < (3:ℝ)/4 := by nlinarith
      linarith
    · intro
      linarith
  have e : 4.4*√θ-2*θ ≤ D := by
    refine le_trans ?_ d
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have f := sq_nonneg ((R+2)*√θ-2.2)
    rw [sub_sq,mul_pow,h] at f
    linarith only [f]
  constructor
  · intro l
    have f : √θ < (3:ℝ)/4 := by nlinarith
    have sp := Real.sqrt_pos_of_pos ht
    nlinarith only [h,e,mul_pos sp (sub_pos.mpr f)]
  · intro l
    have f : 0.70 < √θ := by nlinarith
    have g : √θ < 1 := by nlinarith
    nlinarith only [h,e,mul_pos (sub_pos.mpr f) (sub_pos.mpr g), f]

theorem geometric {θ D : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (small : θ ≤ 1/2 → 29/10*√θ < D) (large : 1/2 ≤ θ → 2 < D) :
    23 < W₂ θ*D*√D ∧ 2 < W θ*D*√(1-θ) := by
  have n := sub_pos.mpr ht'
  have u := Real.sq_sqrt ht.le
  have s := Real.sqrt_nonneg θ
  have hd : 2*√θ < D := by
    rcases le_total θ (1/2) with h|h
    · linarith [small h]
    · have : √θ < 1 := by nlinarith
      linarith [large h]
  have d : 0 < D := by linarith
  constructor
  · rcases le_total θ (1/2) with h|h
    · have w₂ : 4/θ ≤ W₂ θ := le_add_of_nonneg_left (by positivity)
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right w₂ d.le) (Real.sqrt_nonneg D))
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ ht]
      apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
      have a := pow_lt_pow_left₀ (small h) (by positivity) (show (6:ℕ) ≠ 0 by decide)
      rw [mul_pow,show (√θ)^6 = θ^3 by rw [show 6 = 2*3 by rfl,pow_mul,u]] at a
      rw [mul_pow (4*D),show (√D)^4 = D^2 by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt d.le]]
      linarith only [a,mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3),
        pow_pos ht 3]
    · have j : (1.4:ℝ) < √D := by
        nlinarith [large h,Real.sq_sqrt d.le,Real.sqrt_nonneg D]
      have q := mul_lt_mul_of_pos_right (large h) (by norm_num : (0:ℝ)<9)
      have r := mul_le_mul_of_nonneg_right (W₂_min ht ht') d.le
      nlinarith only [q,r,j,mul_lt_mul_of_pos_left j (by linarith only [q,r] : 0 < W₂ θ*D)]
  · have e : 1/(θ*(1-θ)) ≤ W θ := by
      unfold W
      field_simp
      linarith only [ht']
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e d.le) (Real.sqrt_nonneg (1-θ)))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    have ge : θ*(1-θ) ≤ 1 := by nlinarith [sq_nonneg θ]
    have edge : θ*(1-θ) ≤ √θ*√(1-θ) := by
      rw [← Real.sqrt_mul ht.le]
      exact Real.le_sqrt_of_sq_le (by
        simpa only [pow_two,mul_one] using
          mul_le_mul_of_nonneg_left ge (mul_nonneg ht.le n.le))
    linarith only [edge,mul_lt_mul_of_pos_right hd (Real.sqrt_pos_of_pos n)]

/-- An upper bound on a normalized ground primitive. The variable
s is length multiplied by √(z(1-t)). The hypotheses on r and q
correspond to the derivatives of the hyperbolic parameter and the
angular correction. -/
theorem primitive {b μ : ℝ} {Y V r q : ℝ → ℝ} (hb : 0 ≤ b) (hμ : 0 ≤ μ)
    (h : ∀ s ∈ Icc 0 b, 0 ≤ Y s ∧ Y s ≤ 1 ∧ V s ≤ μ ∧
       0 ≤ q s ∧ 1 ≤ r s+q s)
    (i : IntervalIntegrable (fun s => Y s*V s) volume 0 b)
    (j : IntervalIntegrable (fun s => Y s*r s) volume 0 b)
    (k : IntervalIntegrable q volume 0 b)
    (part : (∫ s in (0:ℝ)..b, Y s*r s) ≤ c) :
    (∫ s in (0:ℝ)..b, Y s*V s) ≤ μ*(c+∫ s in (0:ℝ)..b, q s) := by
  have p (s : ℝ) (hs : s ∈ Icc 0 b) : Y s*V s ≤ μ*(Y s*r s+q s) := by
    obtain ⟨hy,hy',hv,hq,e⟩ := h s hs
    have f : Y s ≤ Y s*r s+q s := by
      linarith only [mul_le_mul_of_nonneg_left e hy,mul_le_mul_of_nonneg_right hy' hq]
    linarith only [mul_le_mul_of_nonneg_left f hμ,mul_le_mul_of_nonneg_left hv hy]
  have z := intervalIntegral.integral_mono_on hb i ((j.add k).const_mul μ) p
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add j k] at z
  exact z.trans (mul_le_mul_of_nonneg_left (add_le_add part le_rfl) hμ)

theorem integrated {b μ : ℝ} {Y C r q σ : ℝ → ℝ} (hb : 0 ≤ b)
    (h : ∀ s ∈ Icc 0 b, 0 ≤ Y s ∧ Y s ≤ 1 ∧ 0 ≤ C s ∧ C s ≤ μ*(c+σ s) ∧
      0 ≤ σ s ∧ σ s ≤ σ b ∧ 0 ≤ q s ∧ 0 ≤ r s ∧ 1 ≤ r s+q s)
    (i : IntervalIntegrable (fun s => Y s*C s^2) volume 0 b)
    (j : IntervalIntegrable (fun s => Y s*r s) volume 0 b)
    (k : IntervalIntegrable (fun s => (c+σ s)^2*q s) volume 0 b)
    (init : σ 0 = 0) (der : ∀ s ∈ Icc 0 b, HasDerivAt σ (q s) s)
    (part : (∫ s in (0:ℝ)..b, Y s*r s) ≤ c) :
    (∫ s in (0:ℝ)..b, Y s*C s^2) ≤ μ^2*K (σ b) := by
  have hc : 0 < c := by norm_num [c]
  have p (s : ℝ) (hs : s ∈ Icc 0 b) :
      Y s*C s^2 ≤ μ^2*((c+σ b)^2*(Y s*r s)+(c+σ s)^2*q s) := by
    obtain ⟨hy,hy',hC,e,hs₁,hs₂,hq,hr,f⟩ := h s hs
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC e 2) hy
    rw [mul_pow] at a
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg hc.le hs₁) (add_le_add le_rfl hs₂) 2) (mul_nonneg hy hr)
    have z := mul_le_mul_of_nonneg_right hy' (mul_nonneg (sq_nonneg (c+σ s)) hq)
    have w := mul_le_mul_of_nonneg_left f (mul_nonneg hy (sq_nonneg (c+σ s)))
    linarith only [a,mul_le_mul_of_nonneg_left d (sq_nonneg μ),
      mul_le_mul_of_nonneg_left z (sq_nonneg μ),mul_le_mul_of_nonneg_left w (sq_nonneg μ)]
  have a := intervalIntegral.integral_mono_on hb i
    (((j.const_mul ((c+σ b)^2)).add k).const_mul (μ^2)) p
  have ft : (∫ s in (0:ℝ)..b, (c+σ s)^2*q s) =
      (c+σ b)^3/3-(c+σ 0)^3/3 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (c+σ s)^3/3) _ k
    intro x hx
    rw [uIcc_of_le hb] at hx
    convert ((((der x hx).const_add c).pow 3).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (j.const_mul _) k,
    intervalIntegral.integral_const_mul,ft,init] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold K
  linarith only [mul_le_mul_of_nonneg_left part (sq_nonneg (c+σ b))]

/-- The last coefficient comparison, in the dimensionless variables.
L bounds the quantity to be absorbed, R is the terminal log slope
times the free length, D the difference of squared free phases. -/
theorem absorb {θ D t R v s e L : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hd : 0 < D) (hr : 0 < R)
    (hv : 0 < v) (vt : v^2 = t) (vt' : v ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 11/7*v)
    (he : 1/2 ≤ e) (hL : L ≤ 2*R*K s/(v*D*√D))
    (hp : R*√(1-θ) ≤ v*√D)
    (w₁ : 23 < W₂ θ*D*√D) (w₂ : 2 < W θ*D*√(1-θ)) :
    L < (1-t)*e^2*W θ+17/30*R*W₂ θ := by
  have n := sub_pos.mpr hθ'
  have w : 0 < W θ := by unfold W; positivity
  have ss := Real.sqrt_pos_of_pos n
  have sd := Real.sqrt_pos_of_pos hd
  have h13 : 13*R/(D*√D) < 17/30*R*W₂ θ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left w₁ hr,hr]
  have a : 2*R*K s/(v*D*√D) ≤
      13*R/(D*√D)+(1-t)/(2*D*√(1-θ)) := by
    have k := K_bound hs hv.le vt' hs'
    have ht : t ≤ v := by nlinarith
    have ee := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr vt')
    have nn := mul_le_mul_of_nonneg_right ht (mul_pos hv sd).le
    field_simp
    linarith only [mul_le_mul_of_nonneg_right k (mul_pos hr ss).le,ee,nn]
  have b : (1-t)/(2*D*√(1-θ)) ≤ (1-t)*e^2*W θ := by
    have ht : 0 ≤ 1-t := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have ee : 1/4 ≤ e^2 := by nlinarith
    have r := mul_le_mul ee w₂.le (by norm_num)
      (sq_nonneg e)
    linarith only [mul_le_mul_of_nonneg_left r ht]
  exact lt_of_le_of_lt (hL.trans a) (by linarith only [h13,b])

end Spectral.DoubleCost
