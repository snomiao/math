import Spectral.DoublePhase
import Spectral.ContactCurvature

/-! Curvature of the two-mode branch. The second variation is
assembled from scalar bounds. The spectral derivative formula,
the primitive equations and integration by parts enter explicitly. -/
noncomputable section
open Real MeasureTheory Spectral.DoubleCost Spectral.DoubleFree
namespace Spectral.DoubleUpper

theorem modes {x y : ℝ} (p q : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (p+q)^2/(x+y) ≤ p^2/x+q^2/y := by
  field_simp
  linarith only [sq_nonneg (p*y-q*x)]

theorem ground {t k : ℝ} (ζ n C : ℝ)
    (ht' : t < 1) (cases : k = 1 ∨ k = t) :
    t*(ζ-(1-k)*n*C)^2 ≤ ζ^2+t*(1-k)*n^2*C^2 := by
  rcases cases with eq|eq <;> rw [eq]
  · linarith only [mul_le_mul_of_nonneg_right ht'.le (sq_nonneg ζ)]
  · linarith only [mul_nonneg (sub_nonneg.mpr ht'.le) (sq_nonneg (ζ+t*n*C))]

/-- The pointwise identity used in integrating the primitive K.
The positive remainder uses the strict increase of the slope p. -/
theorem flux {X w K : ℝ → ℝ} {x ξ ζ p r θ d : ℝ}
    (hx : 0 < X x) (hw : 0 < w x) (hθ : θ < 1) (hd : 0 < d)
    (dx : HasDerivAt X (2*p*X x) x)
    (dw : HasDerivAt w ((1-θ)*d-2*r*w x) x)
    (dk : HasDerivAt K (2*w x*X x*ξ) x)
    (rel : w x = p-r) (defK : K x = X x*(ξ-ζ)) :
    ∃ D : ℝ, HasDerivAt (fun y => K y^2/(2*w y*X y)) D x ∧ D ≤ X x*(ξ^2-ζ^2) := by
  refine ⟨_, (dk.pow 2).div ((dw.const_mul 2).mul dx) (by positivity),?_⟩
  have t := sub_pos.mpr hθ
  have rem : 0 ≤ (1-θ)*d*X x*(ξ-ζ)^2 := by positivity
  simp only [Pi.pow_apply]
  rw [defK,show p = w x+r by linarith only [rel]]
  norm_num
  field_simp
  linarith only [rem,mul_nonneg hx.le rem,show 0 ≤ (1-θ)*d*(ξ-ζ)^2 by positivity]

/-- A sharpened dual estimate at each contact point. T and b are
the terminal values of θ and X, and p is the terminal slope. -/
theorem dual {k T X Y θ w b p : ℝ} (x β : ℝ) (hk : 0 < k)
    (hX : 0 < X) (hw : 0 ≤ w) (hθ : 0 < θ) (hθ' : θ < 1)
    (relation : Y*θ = k*X) (bound : X*w ≤ b*p*θ/T*(1-θ)) :
    (2*β)*(2*w*X*x)-(β^2*b*p/(k*T))*(4*w*θ^2) ≤ (Y-k*X)*x^2 := by
  have a := ContactCurvature.dual (t:=1) (j:=1) x β hk hX hw hθ hθ'
    relation bound (by norm_num)
  rw [one_mul,mul_one] at a
  convert a using 1
  ring

theorem integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y θ w x : Ω → ℝ} {k T b p n H : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hb : 0 < b) (hp : 0 < p)
    (hyp : ∀ᵐ a ∂μ, 0 < X a ∧ 0 ≤ w a ∧ 0 < θ a ∧ θ a < 1 ∧
      Y a*θ a = k*X a ∧ X a*w a ≤ b*p*θ a/T*(1-θ a))
    (i₁ : Integrable (fun a => 2*w a*X a*x a) μ)
    (i₂ : Integrable (fun a => 4*w a*θ a^2) μ)
    (i₃ : Integrable (fun a => (Y a-k*X a)*x a^2) μ)
    (mass : (∫ a, 2*w a*X a*x a ∂μ) = -n*b*H)
    (inc : (∫ a, 4*w a*θ a^2 ∂μ) ≤ T^2) :
    k*b*n^2*H^2/(p*T) ≤ ∫ a, (Y a-k*X a)*x a^2 ∂μ := by
  let β := -(k*n*H)/(p*T)
  have e := integral_mono_ae ((i₁.const_mul (2*β)).sub' (i₂.const_mul (β^2*b*p/(k*T))))
    i₃ (by
      filter_upwards [hyp] with a ha
      obtain ⟨hX,hw,hθ,hθ',r,h⟩ := ha
      exact dual (x a) β hk hX hw hθ hθ' r h)
  rw [integral_sub (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,
    integral_const_mul,mass] at e
  have nn : 0 ≤ β^2*b*p/(k*T) := by positivity
  refine le_trans ?_ ((sub_le_sub_left (mul_le_mul_of_nonneg_left inc nn) _).trans e)
  dsimp [β]
  exact le_of_eq (by field_simp; ring)

/-- The two integrated pieces control W times the square of the
endpoint displacement, with strictness at zero moment when the
weighted square is nonzero. -/
theorem contact {k b p n T H l Δ U I : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hp : 0 < p) (ht : 0 < T) (ht' : T < 1)
    (hl : 0 < l) (hd : 0 < Δ) (hh : l*Δ ≤ H)
    (bound : k*b*n^2*H^2/(2*(1-T)*p)+U ≤ I)
    (dual_bound : k*b*n^2*H^2/(p*T) ≤ U) (ne : n = 0 → 0 < U) :
    k*b*n^2*l^2/(2*p)*(W T*Δ^2) ≤ I ∧ (n = 0 → 0 < I) := by
  have h := sub_pos.mpr ht'
  have wp : 0 < W T := by unfold W; positivity
  constructor
  · have a := pow_le_pow_left₀ (mul_pos hl hd).le hh 2
    have b' := mul_le_mul_of_nonneg_left a
      (show 0 ≤ k*b*n^2/(2*p)*W T by positivity)
    rw [mul_pow] at b'
    have c : k*b*n^2/(2*p)*W T*H^2 =
        k*b*n^2*H^2/(2*(1-T)*p)+k*b*n^2*H^2/(p*T) := by
      unfold W
      field_simp
    rw [c] at b'
    convert b'.trans ((add_le_add le_rfl dual_bound).trans bound) using 1
    ring
  · intro z
    have ui : U ≤ I := by simpa [z] using bound
    exact (ne z).trans_le ui

/-- Assembly of the curvature test. Here I is the difference of
the two contact integrals, Z the ground cost and P,S the two
second derivatives in the free interval. The first hypothesis
on the spectral derivative J is the integrated Hessian bound. -/
theorem curvature {k b p n T l Δ I t Y P S e B Z J : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hp : 0 < p) (hT : 0 < T)
    (hl : 0 < l) (hB : 0 < B) (ht' : t < 1)
    (cases : k = 1 ∨ k = t)
    (amp : Y*T = k*b)
    (free : reserve T (p*l) k e <
      W T*Δ^2+k^2/T*(p*l*S/l^3)-t*(p*l*P/l^3))
    (cost : k = t → 2*t*p*Z/(b*l^2) <
      (1-t)*e^2*W T+17/30*(p*l)*W₂ T)
    (base : k*b*n^2*l^2/(2*p)*(W T*Δ^2) ≤ I)
    (ne : n = 0 → 0 < I)
    (hess : I+k*(1-k)*n^2*(1/B-t*Z)+n^2/2*(k^2*Y*S-k*t*b*P) ≤ J) :
    0 < J := by
  by_cases h : n = 0
  · exact (ne h).trans_le (by simpa [h] using hess)
  have k₁ : k ≤ 1 := cases.elim (fun e => e.le) (fun e => e.trans_le ht'.le)
  have covered : (1-k)*(2*t*p*Z/(b*l^2)) ≤ reserve T (p*l) k e := by
    unfold reserve
    rcases cases with eq|eq
    · rw [eq]
      simp
    · rw [eq]
      exact mul_le_mul_of_nonneg_left (cost eq).le (sub_nonneg.mpr ht'.le)
  have a := mul_pos (show 0 < k*b*n^2*l^2/(2*p) by positivity)
    (sub_pos.mpr (covered.trans_lt free))
  have term : k*b*n^2*l^2/(2*p)*(W T*Δ^2+k^2/T*(p*l*S/l^3)-t*(p*l*P/l^3)
      -(1-k)*(2*t*p*Z/(b*l^2))) =
      k*b*n^2*l^2/(2*p)*(W T*Δ^2)+n^2/2*(k^2*Y*S-k*t*b*P)-k*(1-k)*n^2*t*Z := by
    rw [show Y = k*b/T from (eq_div_iff hT.ne').mpr amp]
    field_simp
    ring
  rw [term] at a
  have extra : 0 ≤ k*(1-k)*n^2*(1/B) := by
    have d := sub_nonneg.mpr k₁
    positivity
  linarith only [a,extra,hess,base]

/-- In a kernel direction the derivative of the two weights
in the normalized trace makes no contribution. -/
theorem cancellation {u v dx dy x y A B C : ℝ}
    (mass : dx+dy = 0) (mom : x = y)
    (dot : u*A+v*B-C+dx*x+dy*y = 0) :
    u*A+v*B-C = 0 := by
  linarith only [congrArg (· * y) mass,congrArg (dx * ·) mom,dot]

end Spectral.DoubleUpper
