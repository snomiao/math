import Spectral.PositiveUpper
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Curvature at a Neumann contact. We use the free spectral slopes
and their two derivative identities, then work on the constrained
interval with the primitive of the varying measure. -/
noncomputable section
open Real MeasureTheory
namespace Spectral.ContactCurvature

/-- K and J are the two squared frequencies, l is the free length.
a and b are first spectral derivatives of the two logarithmic slopes,
and A and B are the corresponding second derivatives. -/
theorem free_bounds {l K J p r a b A B k : ℝ}
    (hl : 0 < l) (hK : 0 < K) (hJ : 4*K < J) (hJl : 1 ≤ J*l^2)
    (hp : l*K < p) (hr : 0 ≤ r) (hrp : r < p) (hk : k ≤ 1)
    (fa : 2*K*a = p+l*(K+p^2)) (fb : 2*J*b = r+l*(J+r^2))
    (sa : 2*K*A = l+(2*l*p-1)*a) (sb : 2*J*B = l+(2*l*r-1)*b) :
    0 < B ∧ l < a ∧ 3/4*(a-l/2) < a-k*b ∧ p*A < 2*(a-l/2)^2 := by
  have hj : 0 < J := by linarith
  have h₁ : l < a := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*K by positivity)
    linarith only [hp,fa,mul_nonneg hl.le (sq_nonneg p)]
  have h₂ : 0 ≤ b-l/2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*J by positivity)
    linarith only [fb,hr,mul_nonneg hl.le (sq_nonneg r)]
  have hb : 0 < b := by linarith only [hl,h₂]
  have h₃ : 0 < B := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*J by positivity)
    rw [sb]
    by_cases h : 1 ≤ 2*l*r
    · exact add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr h) hb.le)
    have small : b < l := by
      have hh : (l*r)^2 < (1/2 : ℝ)^2 := by
        exact (sq_lt_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ l*(2*J) by positivity)
      linarith only [congrArg (fun x => l*x) fb,hh,h,hJl]
    linarith only [small, mul_nonneg (mul_nonneg hl.le hr) hb.le]
  have h₄ : 4*(b-l/2) < a-l/2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*K by positivity)
    have c := mul_nonneg (sub_nonneg.mpr hJ.le) h₂
    have d := mul_nonneg hl.le (sub_nonneg.mpr (sq_le_sq₀ hr (hr.trans hrp.le) |>.mpr hrp.le))
    linarith only [c,d,hrp,fa,fb]
  have h₅ := mul_le_mul_of_nonneg_right hk hb.le
  refine ⟨h₃,h₁,by linarith only [h₄,h₅],?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*K by positivity)
  have e : 2*K*(2*(a-l/2)^2)-2*K*(p*A) = (3*p-2*l*K)*a+K*l^2-p*l := by
    linear_combination 2*a*fa - p*sa
  have h₆ := mul_pos (sub_pos.mpr hp) (hl.trans h₁)
  have h₇ := mul_pos (sub_pos.mpr h₁) (hr.trans_lt hrp)
  linarith only [e,h₆,h₇,mul_nonneg hK.le (sq_nonneg l)]

theorem endpoint_margin {a l k b p A t θ : ℝ}
    (hl : 0 < l) (ha : l < a) (hd : 3/4*(a-l/2) < a-k*b)
    (hA : p*A < 2*(a-l/2)^2) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    p*A < (a-k*b)^2 * (1/(1-θ)+1/(t*θ)) := by
  have u : 0 < 1-θ := sub_pos.mpr hθ₁
  have v : 0 < t*θ := by positivity
  have hh : 4 ≤ 1/(1-θ)+1/(t*θ) := by
    have h : 4 ≤ 1/(1-θ)+1/θ := by
      field_simp
      nlinarith only [sq_nonneg (2*θ-1)]
    exact h.trans (add_le_add (le_refl _) (one_div_le_one_div_of_le v
      (by simpa using mul_le_mul_of_nonneg_right ht₁ hθ.le)))
  have d := (sq_lt_sq₀ (by linarith only [hl,ha] : 0 ≤ 3/4*(a-l/2))
    (by linarith only [hl,ha,hd])).mpr hd
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (a-k*b)),d,hA,sq_nonneg (a-l/2)]

theorem quotient {g θ t : ℝ} (hg : 0 < g) (hθ : g ≤ θ) (hθ' : θ < 1)
    (ht : 0 < t) (ht' : t < 1) :
    (1-t*θ)*(θ-g)/(θ*(1-t*g))+t*θ < 1 := by
  have htg := mul_lt_one_of_nonneg_of_lt_one_left ht.le ht' (hθ.trans hθ'.le)
  have htθ := mul_lt_one_of_nonneg_of_lt_one_left ht.le ht' hθ'.le
  have h := hg.trans_le hθ
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (mul_pos h (sub_pos.mpr htg))]
  linarith only [mul_pos hg (sq_pos_of_pos (sub_pos.mpr htθ))]

/-- x denotes the higher primitive divided by the squared higher mode,
and u is the difference of the two such quotients divided by w. -/
def flux (B t k m X V w u x : ℝ) :=
  X*(2*w*u*x-(((1-t)*B*V+w^2)/2*u^2-(1-k)*m*V*u))

def bulk (k t X Y w u x : ℝ) := Y*x^2-k*t*X*(x-w*u)^2

def loss (B k m : ℝ) := k*(1-k)*m^2/B

/-- The coefficients in the integration by parts and the remainder
are (l,j). The last parameter is the weight in the moment bound. -/
def Branch (t k l j X Y W : ℝ) : Prop :=
  (k = 1 ∧ l = 1 ∧ j = 1 ∧ W = Y) ∨
  (k = t ∧ 1/2 ≤ t ∧ l = 1 ∧ j = 1 ∧ W = Y) ∨
  (k = t ∧ t ≤ 1/2 ∧ l = 4/3 ∧ j = 2 ∧ W = X)

theorem parts {B t k l j X Y W θ w V : ℝ} (m u x : ℝ)
    (hB : 0 < B) (ht : 0 < t) (ht' : t < 1) (hX : 0 < X) (hV : 0 ≤ V)
    (hθ : 0 < θ) (relation : Y*θ = k*X)
    (h : w^2 ≤ (1-t)*B*V)
    (hh : (1-t)*B*V*(t*θ) ≤ (1-t)*B*V-w^2) (branch : Branch t k l j X Y W) :
    k*t*l*flux B t k m X V w u x + (Y-j*k*t*X)*x^2 ≤
       bulk k t X Y w u x + loss B k m * (V*W) := by
  unfold Branch at branch
  unfold bulk flux loss
  have t' := sub_pos.mpr ht'
  rcases branch with ⟨hk,hl,hj,hW⟩ | ⟨hk,large,hl,hj,hW⟩ | ⟨hk,small,hl,hj,hW⟩
  all_goals subst k l j W
  · simp only [sub_self,mul_zero,zero_mul,zero_div]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht.le hX.le)
      (sub_nonneg.mpr h)) (sq_nonneg u)]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*B*θ by positivity)
    have extra : 0 ≤ B*θ*t^2*X*((1-t)*B*V-w^2-(1-t)*B*V*(t*θ))*u^2 := by
      have nn := sub_nonneg.mpr hh
      positivity
    have cost : 0 ≤ t*(1-t)*V*X*((t*B*θ*u-m)^2+(2*t-1)*m^2) := by
      have nn : 0 ≤ 2*t-1 := by linarith only [large]
      positivity
    have eq := congrArg (fun a => 2*t*(1-t)*V*m^2*a) relation
    have clear := div_mul_cancel₀ (t*(1-t)*m^2) hB.ne'
    linarith only [cost,extra,eq,congrArg (fun a => 2*θ*V*Y*a) clear]
  · apply le_of_mul_le_mul_left _ hB
    have extra : 0 ≤ B*t^2*X*(4/9)*((1-t)*B*V-w^2)*u^2 := by
      have nn := sub_nonneg.mpr h
      positivity
    have cost : 0 ≤ t*(1-t)*V*X*(2/9*t*(B*u-3*m)^2+(1-2*t)*m^2) := by
      have nn : 0 ≤ 1-2*t := by linarith only [small]
      positivity
    have sq : 0 ≤ B*t^2*X*(x-w*u/3)^2 := by positivity
    have clear := div_mul_cancel₀ (t*(1-t)*m^2) hB.ne'
    linarith only [cost,extra,sq,congrArg (fun a => V*X*a) clear]

/-- Weighted Cauchy--Schwarz in dual form. L is the terminal value
of Xp. The bound on Xw uses monotonicity of uu' on the contact. -/
theorem dual {t k j X Y θ w L : ℝ} (x β : ℝ) (hk : 0 < k)
    (hX : 0 < X) (hw : 0 ≤ w) (hθ : 0 < θ) (hθ' : θ < 1)
    (relation : Y*θ = k*X) (bound : X*w ≤ L*(1-θ)) (jt : j*t ≤ 1) :
    (2*β)*(2*w*X*x) - (2*β^2*L/k)*(2*w*θ) ≤ (Y-j*k*t*X)*x^2 := by
  have h := sub_pos.mpr hθ'
  apply le_of_mul_le_mul_left _ (show 0 < k*θ*(1-θ) by positivity)
  have e : 0 ≤ X*(k*(1-θ)*x-2*β*w*θ)^2 := by positivity
  have f : 0 ≤ k^2*θ*(1-θ)*X*(1-j*t)*x^2 := by
    have n := sub_nonneg.mpr jt
    positivity
  have g : 0 ≤ 4*β^2*w*θ^2*(L*(1-θ)-X*w) := by
    have n := sub_nonneg.mpr bound
    positivity
  have clear := div_mul_cancel₀ (2*β^2*L) hk.ne'
  linarith only [e,f,g,congrArg (fun a => k*(1-θ)*x^2*a) relation,
    congrArg (fun a => θ*(1-θ)*2*w*θ*a) clear]

section Integrals
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y V θ w u x W : Ω → ℝ} {B t k l j m : ℝ}

/-- Integrate the two versions of the square completion. V W has
integral at most one by the normalization of the relevant mode. -/
theorem integrated_parts
    (hB : 0 < B) (ht : 0 < t) (ht' : t < 1) (hk : 0 < k) (hk' : k ≤ 1)
    (hyp : ∀ᵐ a ∂μ, 0 < X a ∧ 0 ≤ V a ∧ 0 < θ a ∧ Y a*θ a = k*X a ∧
      w a^2 ≤ (1-t)*B*V a ∧ (1-t)*B*V a*(t*θ a) ≤ (1-t)*B*V a-w a^2 ∧
      Branch t k l j (X a) (Y a) (W a))
    (i₁ : Integrable (fun a => flux B t k m (X a) (V a) (w a) (u a) (x a)) μ)
    (i₂ : Integrable (fun a => (Y a-j*k*t*X a)*x a^2) μ)
    (i₃ : Integrable (fun a => bulk k t (X a) (Y a) (w a) (u a) (x a)) μ)
    (i₄ : Integrable (fun a => V a*W a) μ)
    (mass : (∫ a, V a*W a ∂μ) ≤ 1) :
    k*t*l * (∫ a, flux B t k m (X a) (V a) (w a) (u a) (x a) ∂μ) +
      (∫ a, (Y a-j*k*t*X a)*x a^2 ∂μ) ≤
      (∫ a, bulk k t (X a) (Y a) (w a) (u a) (x a) ∂μ) + loss B k m := by
  have e := integral_mono_ae ((i₁.const_mul (k*t*l)).add'' i₂)
    (i₃.add'' (i₄.const_mul (loss B k m))) (by
      filter_upwards [hyp] with a ha
      obtain ⟨hX,hV,hθ,r,h,hh,branch⟩ := ha
      exact parts m (u a) (x a) hB ht ht' hX hV hθ r h hh branch)
  rw [integral_add (i₁.const_mul _) i₂,integral_add i₃ (i₄.const_mul _),
    integral_const_mul,integral_const_mul] at e
  have nn : 0 ≤ loss B k m := by
    unfold loss
    have h := sub_nonneg.mpr hk'
    positivity
  exact e.trans (add_le_add le_rfl (mul_le_of_le_one_right nn mass))

/-- The endpoint terms in this estimate come from the primitive at b.
N is the nonnegative contact correction (1-k) times its ground mass. -/
theorem integrated_dual {b p d T N : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hp : 0 < p) (hd : 0 < d) (hT : 0 < T)
    (hN : 0 ≤ N) (jt : j*t ≤ 1)
    (hyp : ∀ᵐ a ∂μ, 0 < X a ∧ 0 ≤ w a ∧ 0 < θ a ∧ θ a < 1 ∧
      Y a*θ a = k*X a ∧ X a*w a ≤ b*p*(1-θ a))
    (i₁ : Integrable (fun a => 2*w a*X a*x a) μ)
    (i₂ : Integrable (fun a => 2*w a*θ a) μ)
    (i₃ : Integrable (fun a => (Y a-j*k*t*X a)*x a^2) μ)
    (mass : (∫ a, 2*w a*X a*x a ∂μ) = -m*(b*d+N))
    (inc : (∫ a, 2*w a*θ a ∂μ) ≤ T) :
    k*b*m^2*d^2/(2*p*T) ≤ ∫ a, (Y a-j*k*t*X a)*x a^2 ∂μ := by
  let β := -(k*m*d)/(2*p*T)
  have e := integral_mono_ae ((i₁.const_mul (2*β)).sub' (i₂.const_mul (2*β^2*(b*p)/k)))
    i₃ (by
      filter_upwards [hyp] with a ha
      obtain ⟨hX,hw,hθ,hθ',r,h⟩ := ha
      exact dual (x a) β hk hX hw hθ hθ' r h jt)
  rw [integral_sub (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,
    integral_const_mul,mass] at e
  have nn : 0 ≤ 2*β^2*(b*p)/k := by positivity
  have h := mul_le_mul_of_nonneg_left inc nn
  refine le_trans ?_ ((sub_le_sub_left h _).trans e)
  dsimp [β]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk.le (sq_nonneg m)) hd.le) hN,
    mul_nonneg (mul_nonneg (sq_nonneg m) hd.le) hN, mul_nonneg (sq_nonneg m) hN]
end Integrals

/-- Conclusion after integration by parts. b is X at the interface,
p is its mode's logarithmic derivative and T is the trace of θ.
U is the remaining weighted square, strictly positive when m = 0
for a nonzero perturbation. A and B are the second derivatives of
the logarithmic slopes on the free interval. -/
theorem curvature {I U k t m b p d T A B Y : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hb : 0 < b) (hp : 0 < p)
    (hT : 0 < T) (hT' : T < 1) (hB : 0 < B) (hY : 0 < Y)
    (margin : p*A < d^2 * (1/(1-T)+1/(t*T)))
    (bound : k*t*(m^2*b*d^2/(2*(1-T)*p)) + U ≤ I)
    (dual_bound : k*b*m^2*d^2/(2*p*T) ≤ U)
    (nontrivial : m = 0 → 0 < U) :
    0 < I + m^2/2 * (k^2*B*Y-k*t*A*b) := by
  by_cases h : m = 0
  · have n := nontrivial h
    have hu : U ≤ I := by simpa [h] using bound
    simpa [h] using n.trans_le hu
  have h1 := sub_pos.mpr hT'
  have pos : 0 < k*t*b*m^2/(2*p) * (d^2 * (1/(1-T)+1/(t*T))-p*A) :=
    mul_pos (by positivity) (sub_pos.mpr margin)
  have e : k*t*b*m^2/(2*p) * (d^2 * (1/(1-T)+1/(t*T))-p*A) =
      k*t*(m^2*b*d^2/(2*(1-T)*p)) + k*b*m^2*d^2/(2*p*T) - m^2/2*(k*t*A*b) := by
    field_simp
  rw [e] at pos
  have nn : 0 ≤ m^2/2*(k^2*B*Y) := by positivity
  linarith only [pos,bound,dual_bound,nn]

theorem nontrivial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y θ x : Ω → ℝ} {k j t : ℝ} (hk : 0 < k) (jt : j*t ≤ 1)
    (h : ∀ᵐ a ∂μ, 0 < X a ∧ 0 < θ a ∧ θ a < 1 ∧ Y a*θ a = k*X a)
    (hi : Integrable (fun a => (Y a-j*k*t*X a)*x a^2) μ)
    (ne : ¬ x =ᵐ[μ] 0) :
    0 < ∫ a, (Y a-j*k*t*X a)*x a^2 ∂μ := by
  have p : ∀ᵐ a ∂μ, 0 < Y a-j*k*t*X a := by
    filter_upwards [h] with a ha
    obtain ⟨hX,hθ,hθ',eq⟩ := ha
    have hy := pos_of_mul_pos_left (eq.symm ▸ mul_pos hk hX : 0 < Y a*θ a) hθ.le
    linarith only [eq,mul_pos hy (sub_pos.mpr hθ'),mul_le_mul_of_nonneg_right jt
      (mul_pos hk hX).le]
  have nn : 0 ≤ᵐ[μ] fun a => (Y a-j*k*t*X a)*x a^2 := by
    filter_upwards [p] with a ha
    exact mul_nonneg ha.le (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg_of_ae nn)
  intro e
  have zero := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp e.symm
  apply ne
  filter_upwards [p,zero] with a ha he
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left ha.ne')

end Spectral.ContactCurvature
