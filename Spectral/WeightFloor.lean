import Spectral.AtomicCurvature

/-! Comparison steps for a positive weight floor. The two jumps have
different strengths. The ODE identities and the bounds on each
interval in the external integer certificate are separate inputs. -/
noncomputable section
open Real MeasureTheory Set
namespace Spectral.WeightFloor

/-- At a contact the ratio of squared values controls the jump. -/
theorem jump_bound {F₁ F₂ m u g w : ℝ} (hm : 0 < m) (hu : 0 < u)
    (left : 0 ≤ F₁) (right : F₂ ≤ 0)
    (jump : F₂-F₁ = -2*m*u^2*(1-g*w)) :
    g*w ≤ 1 := by
  by_contra! h
  linarith only [jump,left,right,mul_pos (show 0 < 2*m*u^2 by positivity) (sub_pos.mpr h)]

/-- Weighted residual after transferring strength h. The upper
variation uses g times the lower strength and the same displacement. -/
def residual (g h D A S k s : ℝ) :=
  -g*s*A^3 + D*(S+g*h)*A^2 + D^2*h*((3*S^2+(g*h)^2)/4-k)

def curvature (g h w S K L : ℝ) :=
  K^2+w*L^2-((1-g^2*w)*h^2+w*(1-w)*S^2)/4

theorem difference {g h D A B S w K L s t : ℝ}
    (contact : A^2-w*B^2 = 1-w) (tangent : h*S*D = 1-B^2) :
    residual 1 h D A (w*S) (K^2) s - w*residual g h D B S (-(L^2)) t =
    -s*A^3+g*w*t*B^3+(A^2-g*w*B^2)*h*D-h*D^2*curvature g h w S K L := by
  unfold residual curvature
  linarith only [congrArg (fun x => D*w*S*x) contact,
    congrArg (fun x => D*w*S*(1-w)*x) tangent]

theorem curvature_identity (g h w S K L : ℝ) :
    K^2+w*L^2+((h+w*S)/2)^2-w*((g*h+S)/2)^2 =
    curvature g h w S K L + (1-g*w)*h^2/2 - (g-1)*w*h*((g*h+S)/2) := by
  unfold curvature
  ring

/-- Split the chord estimate into its constant part and the loss
of height of the upper mode. -/
theorem chord_terms {g h w r B L : ℝ}
    (hg : 1 ≤ g) (hw : 0 < w) (hh : 0 < h) (hh' : h < 1)
    (hgw : g*w ≤ 1) (hr : g*h ≤ r) (hL : 0 < L)
    (hb : 1-B^2 ≤ 2*r+L^2) :
    (1-g*w+(g-1)*w*(1-B^2))*h/2 <
      (1-g*w)*h*(1-h/2)+(g-1)*w*h*r+2/3*w*L^2*r := by
  have hp := sub_nonneg.mpr hgw
  have hp' := sub_nonneg.mpr hg
  have h₁ : 3*((g-1)*h) < 4*r := by
    linarith only [hr,hh,mul_nonneg hp' hh.le]
  linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos hw (sq_pos_of_pos hL)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (g-1)*w*h by positivity),
    mul_le_mul_of_nonneg_left hh'.le (mul_nonneg hp hh.le)]

theorem chord_strict {g h w r A B K L I : ℝ}
    (hg : 1 ≤ g) (hw : 0 < w) (hh : 0 < h) (hh' : h < 1)
    (hgw : g*w ≤ 1) (hr : g*h ≤ r) (hL : 0 < L)
    (ha : exp (-K) ≤ A) (ha' : A < 1)
    (hb : 1-B^2 ≤ 2*r+L^2) (hab : B^2 < A^2)
    (contact : A^2-w*B^2 = 1-w)
    (lower : (1-g*w)*h*(1-h/2)+(g-1)*w*h*r+
        2/3*w*L^2*r+2/3*K^2*(1-A^2) ≤ I) :
    (A^2-g*w*B^2)*h < 4*A*I := by
  have hp := (exp_pos _).trans_le ha
  have hz : 0 < A^2-g*w*B^2 := by
    linarith only [hab,mul_le_mul_of_nonneg_right hgw (sq_nonneg B)]
  have hmain : (A^2-g*w*B^2)*h/2+2/3*K^2*(1-A^2) < I := by
    linarith only [lower,chord_terms hg hw hh hh' hgw hr hL hb,
      congrArg (· * h) contact]
  have hs : 0 ≤ 1-A^2 := by nlinarith only [hp,ha']
  have hz' : 0 < (A^2-g*w*B^2)*h := mul_pos hz hh
  have hi : 0 < I := by
    linarith only [hz',hmain,mul_nonneg (sq_nonneg K) hs]
  rcases le_or_gt (1/2:ℝ) A with hA|hA
  · linarith only [hmain,mul_nonneg (sq_nonneg K) hs,
      mul_le_mul_of_nonneg_right hA hi.le]
  have hlog : exp (-K) < exp (-log 2) := by
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)]
    simpa [one_div] using ha.trans_lt hA
  have hK : (2:ℝ)/3 < K := by
    linarith only [exp_lt_exp.mp hlog,log_two_gt_d9]
  have h₁ : (4:ℝ)/9 ≤ K^2 := by nlinarith only [hK]
  have h₂ : (3:ℝ)/4 ≤ 1-A^2 := by nlinarith only [hp,hA]
  have h₃ : 1/8 < I := by
    linarith only [hmain,hz',mul_le_mul h₁ h₂ (by norm_num) (sq_nonneg _)]
  have h₄ : 0 < g := lt_of_lt_of_le zero_lt_one hg
  linarith only [mul_lt_mul_of_pos_left h₃ hp,mul_lt_mul_of_pos_left hA hp,
    mul_lt_mul_of_pos_left hh' hz,show 0 ≤ g*w*B^2 by positivity]

theorem hessian_negative {g h w D A B I s t : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hw : 0 < w) (hgw : g*w ≤ 1) (hb : 0 ≤ B) (hab : B < A)
    (hs : 1 ≤ s) (ht : t ≤ 1)
    (cmp : (A^2-g*w*B^2)*h < 4*A*I) :
    -s*A^3+g*w*t*B^3+(A^2-g*w*B^2)*h*D-h*D^2*I < 0 := by
  have ha := hb.trans_lt hab
  have h₀ : 0 < A^2-g*w*B^2 := by
    have a : B^2 < A^2 := by gcongr
    linarith only [a,mul_le_mul_of_nonneg_right hgw (sq_nonneg B)]
  have h₁ : -s*A^3+g*w*t*B^3 ≤ -(A^2-g*w*B^2)*A := by
    linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ g*w*B^3 by positivity),
      mul_le_mul_of_nonneg_left hab.le (show 0 ≤ g*w*B^2 by positivity)]
  rcases eq_or_ne D 0 with hd|hd
  · rw [hd]
    linarith only [h₁,mul_pos h₀ ha]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*A by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_lt_mul_of_pos_left cmp (mul_pos hh (sq_pos_of_ne_zero hd)),
    mul_nonneg h₀.le (sq_nonneg (2*A-h*D))]

/-- The contact identity with two jump strengths. The square
brackets in the exclusion test are represented by d and e. -/
theorem contact_reduction {r X Y m M d e a b : ℝ}
    (hd : 2*d=X-m+a) (he : 2*e=Y-M-b)
    (contact : 2*(X-m)-(2-r)*d=2*(Y-M)-(2-r)*e) :
    (2+r)*(X-Y+M-m)=(2-r)*(a+b) := by
  linarith only [contact,congrArg (fun z => (2-r)*z) hd,
    congrArg (fun z => (2-r)*z) he]

theorem mass_fraction {r X Y m M d e : ℝ} (h : m ≤ M) (h' : Y < X)
    (hde : e ≤ d)
    (contact : 2*(X-m)-(2-r)*d=2*(Y-M)-(2-r)*e) : r < 2 := by
  by_contra! hr
  linarith only [contact,h,h',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hde)]

/-- Domain test from the right logarithmic slope. The variable v
is the normalized excess of the squared ground wave number. -/
theorem slope_domain {K P m M u r v : ℝ} (hm : 0 < m)
    (hm' : m < 1) (hM : 0 < M) (hr : 0 < r) (hp : 0 < P)
    (ratio : u*M=m) (excess : K^2-m^2=m*M*v)
    (right : P+r*m ≤ K) (left : (m-P)*(1-m) ≤ K^2-m^2) :
    u*(r^2-1) ≤ v ∧ r*(r+2)*u*(1-m) ≤ v*(1+(1+2*r)*m) := by
  have hk : (r*m)^2 ≤ K^2 := by
    have hl : r*m ≤ K := by linarith only [hp,right]
    gcongr
  have link : m*M*u = m^2 := by rw [mul_assoc,mul_comm M,ratio,sq]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < m*M by positivity)
    linarith only [hk,excess,congrArg (fun z => z*(r^2-1)) link]
  have hl : (1+r)^2*m^2-2*(1+r)*m*((1+r)*m-K) ≤ K^2 := by
    linarith only [sq_nonneg ((1+r)*m-K)]
  have hlow : ((1+r)*m-K)*(1-m) ≤ K^2-m^2 :=
    le_trans (mul_le_mul_of_nonneg_right
      (show (1+r)*m-K ≤ m-P by linarith only [right]) (sub_nonneg.mpr hm'.le)) left
  apply le_of_mul_le_mul_left _ (show 0 < m*M by positivity)
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hm'.le),
    mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2*(1+r)*m by positivity),
    congrArg (fun z => z*(1+(1+2*r)*m)) excess,
    congrArg (fun z => z*r*(r+2)*(1-m)) link]

/-- Lower bound on the integral of the first variation. It uses the
same initial-segment comparison as for the additive ground mode. -/
theorem integral_bound {f g : ℝ → ℝ} {α I C Z : ℝ}
    (ha : 0 < α) (hi : 0 < I) (hc : C ≤ 1)
    (hf : Continuous f) (hg : Continuous g)
    (total : (∫ x in (0:ℝ)..1, f x^2) ≤ (1-C)*I)
    (average : ∀ v ∈ Icc (0:ℝ) 1, α*(∫ x in (0:ℝ)..v, f x^2) ≤
      (1-f v^2)*(∫ x in (0:ℝ)..1, f x^2))
    (bound : ∀ v ∈ Icc (0:ℝ) 1, f v^2 ≤ 1)
    (identity : ∀ v ∈ Icc (0:ℝ) 1,
      I*f v^2*g v = -(1-C)*I + α*(∫ x in (0:ℝ)..v, f x^2))
    (curv : (∫ x in (0:ℝ)..1, f x^2*g x^2) ≤ α*Z) :
    (1-C)^2*((∫ x in (0:ℝ)..1, f x^2)/α) ≤ Z := by
  rw [← mul_div_assoc, div_le_iff₀ ha, mul_comm Z, ← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (((hf.pow 2).intervalIntegrable _ _).const_mul _)
    (((hf.pow 2).mul (hg.pow 2)).intervalIntegrable _ _) ?_) curv
  intro x hx
  have h := (average x hx).trans (mul_le_mul_of_nonneg_left total
    (sub_nonneg.mpr (bound x hx)))
  by_cases hzero : f x = 0
  · simp [hzero]
  have hneg : 1-C ≤ -g x := by
    apply le_of_mul_le_mul_left _ (show 0 < I*f x^2 by positivity)
    linarith only [h,identity x hx]
  have hs : (1-C)^2 ≤ (-g x)^2 := by
    have := sub_nonneg.mpr hc
    gcongr
  rw [neg_sq] at hs
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- Universal upper bound for the normalized mass correction. -/
theorem correction_cap {u E C : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (he : (2-u)*E ≤ 1-u) (hc : C ≤ 4*u*E) :
    C ≤ 11/16 := by
  have hp : 0 < 2-u := by linarith only [hu']
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_left he hu.le,sq_nonneg (u-75/128)]

/-- Lower polynomial test used by each integer interval box. -/
theorem quadratic_positive {A B C t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : 0 < A) (hend : 0 < A+B+C)
    (hcheck : C ≤ 0 ∨ 0 ≤ B ∨ B+2*C ≤ 0 ∨ B^2 < 4*A*C) :
    0 < A+B*t+C*t^2 := by
  rcases le_or_gt C 0 with hc|hc
  · have hs := mul_le_mul_of_nonpos_left (show t^2 ≤ t by nlinarith only [ht,ht']) hc
    rcases eq_or_lt_of_le ht with hz|hz
    · simpa [← hz] using hA
    linarith only [hs,mul_pos hz hend,mul_nonneg hA.le (sub_nonneg.mpr ht')]
  rcases hcheck with h|h|h|h
  · exact (not_le.mpr hc h).elim
  · linarith only [hA,mul_nonneg h ht,mul_nonneg hc.le (sq_nonneg t)]
  · have hh : B+C*(t+1) ≤ 0 := by
      linarith only [h,mul_le_mul_of_nonneg_left ht' hc.le]
    linarith only [hend,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr ht')]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [sq_nonneg (B+2*C*t),h]

/-- From the interval test to the strict ordering of the two
normalized second derivatives. T is the upper normalization correction. -/
theorem central_comparison {M m u c C T y F G L S : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hu : 0 < u) (hu' : u ≤ 1) (hc : 1 ≤ c)
    (hC : 0 ≤ C) (h' : C ≤ M*S) (hy : 0 ≤ y)
    (link : T=c*u*C)
    (ground : (1-C)^2*(1+M*y)-2*C ≤ 2*m*L)
    (upper : M*F=1-2*m*G-3*T)
    (certificate : 0 < F+y*(1-2*M*S)-(4-3*u)*S) :
    G < L := by
  have h₀ : 0 ≤ 4+2*M*y-3*u := by
    linarith only [hu',mul_nonneg hM.le hy]
  have h₁ : u*C ≤ T := by
    linarith only [link,mul_le_mul_of_nonneg_right hc (mul_nonneg hu.le hC)]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [upper,ground,h₁,mul_le_mul_of_nonneg_left h' h₀,
    mul_nonneg (sq_nonneg C) (show 0 ≤ 1+M*y by positivity),
    mul_pos hM certificate]

private theorem first_hyp {t : ℝ} (ht : 0 < t) :
    0 ≤ t*cosh t-sinh t := by
  let f := fun x => x*cosh x-sinh x
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    have de : deriv f x = 1*cosh x+x*sinh x-cosh x := hd.deriv
    rw [de]
    linarith only [mul_pos hx.1 (sinh_pos_iff.mpr hx.1)]
  simpa [f] using hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le

private theorem second_hyp {t : ℝ} (ht : 0 < t) :
    0 ≤ (1+t^2/3)*sinh t-t*cosh t := by
  let f := fun x => (1+x^2/3)*sinh x-x*cosh x
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd := (((hasDerivAt_const x (1:ℝ)).add
      (((hasDerivAt_id' x).pow 2).div_const 3)).mul (hasDerivAt_sinh x)).sub
      ((hasDerivAt_id' x).mul (hasDerivAt_cosh x))
    have de : deriv f x = (0+2*x*1/3)*sinh x+(1+x^2/3)*cosh x -
        (1*cosh x+x*sinh x) := by
      simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,show (2:ℕ)-1=1 from rfl,
        pow_one,Nat.cast_ofNat] using hd.deriv
    rw [de]
    linarith only [mul_nonneg hx.1.le (first_hyp hx.1)]
  simpa [f] using hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le

/-- Hyperbolic counterpart of the trigonometric box estimate. -/
theorem hyp_domain {K m : ℝ} (hk : 0 < K) (hm : K*tanh K < m) (hm' : m < 1) :
    K^2*(1-m/3) < m ∧ 1+3*K^2/10 ≤ K*cosh K/sinh K ∧
      K*cosh K/sinh K ≤ 1+K^2/3 := by
  have hs := sinh_pos_iff.mpr hk
  rw [tanh_eq_sinh_div_cosh,← mul_div_assoc,div_lt_iff₀ (cosh_pos K)] at hm
  have hpos : 0 < m := pos_of_mul_pos_left ((mul_pos hk hs).trans hm) (cosh_pos _).le
  have hbound : K^2*(1-m/3) < m := by
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith only [mul_lt_mul_of_pos_left hm hk,mul_le_mul_of_nonneg_left
      (second_hyp hk) hpos.le]
  have hk' : K^2 < 3/2 := by
    linarith only [hbound,hm',mul_le_mul_of_nonneg_right hm'.le (sq_nonneg K)]
  refine ⟨hbound,?_,(div_le_iff₀ hs).mpr (sub_nonneg.mp (second_hyp hk))⟩
  let f := fun x => x*cosh x-(1+x^2/3-x^4/45)*sinh x
  have hmono : MonotoneOn f (Icc 0 K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 K) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub
      ((((hasDerivAt_const x (1:ℝ)).add (((hasDerivAt_id' x).pow 2).div_const 3)).sub
        (((hasDerivAt_id' x).pow 4).div_const 45)).mul (hasDerivAt_sinh x))
    have de : deriv f x = 1*cosh x+x*sinh x-((0+2*x*1/3-4*x^3*1/45)*sinh x+
        (1+x^2/3-x^4/45)*cosh x) := by
      simpa only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,
        pow_one,Nat.cast_ofNat] using hd.deriv
    rw [de]
    linarith only [mul_nonneg hx.1.le (second_hyp hx.1),
      mul_nonneg (pow_nonneg hx.1.le 3) (first_hyp hx.1)]
  have h : 0 ≤ f K := by
    simpa [f] using hmono (left_mem_Icc.mpr hk.le) (right_mem_Icc.mpr hk.le) hk.le
  unfold f at h
  rw [le_div_iff₀ hs]
  linarith only [h,mul_le_mul_of_nonneg_right hk'.le (mul_nonneg (sq_nonneg K) hs.le)]

/-- The parts where no subdivision in u,v is needed. -/
theorem tail_comparison {M m C T y F G L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hT : 0 ≤ T) (hy : 0 ≤ y)
    (hC : C ≤ M*(11/16))
    (ground : (1-C)^2*(1+M*y)-2*C ≤ 2*m*L)
    (upper : M*F=1-2*m*G-3*T)
    (cert : 11/4 < F ∨ (M ≤ 1/10 ∧ 7 ≤ y ∧ -3 < F)) :
    G < L := by
  apply lt_of_mul_lt_mul_left _ hm.le
  rcases cert with h|⟨hs,h,h'⟩
  · linarith only [upper,ground,hT,hC,mul_lt_mul_of_pos_left h hM,
      mul_nonneg (sq_nonneg (1-C)) (mul_nonneg hM.le hy),sq_nonneg C]
  have h₁ : (6:ℝ)/7 < (1-C)^2 := by
    have h₂ : (93:ℝ)/100 ≤ 1-C := by linarith only [hC,hs]
    nlinarith only [h₂]
  have h₂ := mul_le_mul h₁.le h (by norm_num : (0:ℝ) ≤ 7) (sq_nonneg _)
  have h₃ : 6*M ≤ (1-C)^2*(M*y) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hM.le]
  linarith only [upper,ground,hT,hC,mul_lt_mul_of_pos_left h' hM,h₃,sq_nonneg C,hM]

/-- Normalized second derivative before changing coordinates. -/
def phaseCurv (s M p r a V Y L N D dV dL dN : ℝ) :=
  p/V+(s*p+(r-1)*M*Y)/L-
  ((((3+4*a)*V+2*dV)*L-2*V*dL)*D - V*(dN*L-N*dL))/(2*L*D^2)

/-- The upper expression evaluated by the integer interval test.
b is one or the reciprocal of the normalized wave number. -/
def phaseQuad (b l p r a W Y L N R dV dL dN : ℝ) :=
  (b^2+l^2)/(b*W)-2*(l^2*p+b*(r-1)*Y)/L +
  ((3-2*a)*W+2*dV-2*W*dL/L)*R + W*(N*dL/L-dN)*R^2

set_option maxHeartbeats 800000 in
theorem phase_rescale {s M p r a V Y L N D dV dL dN b l : ℝ}
    (hb : 0 < b) (hM : 0 < M) (hv : 0 < V) (hl : 0 < L) (hd : 0 < D)
    (wave : s*b^2=M^2*l^2) (value : V=s+M^2+2*M*p) :
    1/M - 2*phaseCurv s M p r a V Y L N D dV dL dN - 6*a*V/D =
      phaseQuad b l p r a (b*V/M) (b*Y/M) (b^2*L/M^2) (b*N/M) (M/(b*D))
        (b*dV/M) (b^2*dL/M^2) (b*dN/M) := by
  have s_eq : s=M^2*l^2/b^2 := (eq_div_iff (sq_pos_of_pos hb).ne').mpr wave
  unfold phaseCurv phaseQuad
  rw [s_eq] at value ⊢
  field_simp
  rw [value]
  field_simp
  ring

/-- Extending a comparison from lower endpoints of the three
coefficient intervals to all data in a box. -/
theorem quadratic_box {A B C F G J t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : 0 < A) (hend : 0 < A+B+C)
    (hcheck : C ≤ 0 ∨ 0 ≤ B ∨ B+2*C ≤ 0 ∨ B^2 < 4*A*C)
    (hF : A ≤ F) (hG : B ≤ G) (hJ : C ≤ J) :
    0 < F+G*t+J*t^2 := by
  linarith only [quadratic_positive ht ht' hA hend hcheck,hF,
    mul_le_mul_of_nonneg_right hG ht,mul_le_mul_of_nonneg_right hJ (sq_nonneg t)]

end Spectral.WeightFloor
