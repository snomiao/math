import Spectral.Attractive
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The adjacent-site Hessian and the two curvature tests for
attractive Neumann potentials. The transfer equations, the
integrated profile estimates and the sign of the upper polynomial
are inputs to the corresponding comparisons. -/
noncomputable section
open Real MeasureTheory Set
namespace Spectral.Attractive

/-- Half the second derivative of a matching residual on the
direction (1,-D). The parameters s and k are its fundamental
solution at one and the coefficient in the free equation. -/
def halfHess (h D A S k s : ℝ) :=
  -s*A^3 + D*(S+h)*A^2 + D^2*h*((3*S^2+h^2)/4-k)

theorem difference {h D A B S w K L s t : ℝ}
    (contact : A^2-w*B^2 = 1-w) (tangent : h*S*D = 1-B^2) :
    halfHess h D A (w*S) (K^2) s - w*halfHess h D B S (-(L^2)) t =
    -s*A^3+w*t*B^3+(1-w)*h*D-h*D^2*
      (K^2+w*L^2-(1-w)/4*(h^2+w*S^2)) := by
  unfold halfHess
  linarith only [congrArg (fun x => D*(w*S+h)*x) contact,
    congrArg (fun x => D*w*S*(1-w)*x) tangent]

/-- In the short segment estimate, the chord contribution matters
when the first ratio drops below one half. -/
theorem chord_strict {h w K A I : ℝ} (hh : 0 < h) (hh' : h < 1)
    (hw : 0 < w) (hw' : w < 1) (ha : exp (-1) < A) (ha' : A < 1)
    (hk : exp (-K) ≤ A)
    (lower : (1-w)*h*(1-h/2)+2/3*K^2*(1-A^2) ≤ I) :
    (1-w)*h < 4*A*I := by
  have hp := (exp_pos _).trans ha
  have hw₁ := sub_pos.mpr hw'
  have hz : 0 < (1-w)*h := mul_pos hw₁ hh
  have hsq : 0 ≤ 1-A^2 := by nlinarith only [hp,ha']
  have base : (1-w)*h/2 < I := by
    linarith only [lower,mul_nonneg (sq_nonneg K) hsq,
      mul_lt_mul_of_pos_left hh' hz]
  have hi : 0 < I := (half_pos hz).trans base
  rcases le_or_gt (1/2:ℝ) A with hA|hA
  · linarith only [base,mul_le_mul_of_nonneg_right hA hi.le]
  have hlog : exp (-K) < exp (-log 2) := by
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)]
    simpa [one_div] using hk.trans_lt hA
  have hK : (2:ℝ)/3 < K := by
    linarith only [exp_lt_exp.mp hlog,log_two_gt_d9]
  have h₁ : (4:ℝ)/9 ≤ K^2 := by nlinarith only [hK]
  have h₂ : (3:ℝ)/4 ≤ 1-A^2 := by nlinarith only [hp,hA]
  have small : (1-w)*h < 1 := by
    linarith only [hh',mul_pos hw hh]
  have strict : 13/18*((1-w)*h) < I := by
    linarith only [lower,mul_lt_mul_of_pos_left hh' hz,small,
      mul_le_mul h₁ h₂ (by norm_num) (sq_nonneg _)]
  rw [exp_neg] at ha
  have low : 1 < A*exp 1 := (inv_lt_iff_one_lt_mul₀ (exp_pos _)).mp ha
  have bound : 9/26 < A := by
    linarith only [low,mul_lt_mul_of_pos_right exp_one_lt_d9 hp,hp]
  linarith only [strict,mul_lt_mul_of_pos_right bound hi]

theorem hessian_negative {h w D A B I s t : ℝ} (hh : 0 < h) (hw : 0 < w)
    (hw' : w < 1) (hb : 0 ≤ B) (hab : B < A)
    (hs : 1 ≤ s) (ht : t ≤ 1)
    (contact : A^2-w*B^2 = 1-w) (cmp : (1-w)*h < 4*A*I) :
    -s*A^3+w*t*B^3+(1-w)*h*D-h*D^2*I < 0 := by
  have ha := hb.trans_lt hab
  have h₁ : -s*A^3+w*t*B^3 ≤ -(1-w)*A := by
    linarith only [congrArg (· * A) contact,
      mul_le_mul_of_nonneg_right hs (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_left ht (mul_nonneg hw.le (pow_nonneg hb 3)),
      mul_le_mul_of_nonneg_left hab.le (mul_nonneg hw.le (sq_nonneg B))]
  rcases eq_or_ne D 0 with hd|hd
  · rw [hd]
    linarith only [h₁,mul_pos (sub_pos.mpr hw') ha]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*A by positivity)
  have hd' := sq_pos_of_ne_zero hd
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_lt_mul_of_pos_left cmp (mul_pos hh hd'),
    mul_nonneg (sub_pos.mpr hw').le (sq_nonneg (2*A-h*D))]

/-- The identity converting the logarithmic derivative into
an affine function of the squared attenuation quotient. -/
theorem contact_identity {m h Q X B : ℝ} (hb : B^2 < 1)
    (relation : (Q+m)*B^2=(X-m)*(1-B^2)) :
    (2*Q+h)*B^2/(1-B^2) = 2*(X-m)-(2*m-h)*(B^2/(1-B^2)) := by
  have h' := sub_pos.mpr hb
  field_simp
  linarith only [relation]

theorem contact_mass {m h X Y A B : ℝ} (hA : A^2 < 1)
    (hB : B^2 < A^2) (hX : Y < X)
    (contact : 2*(X-m)-(2*m-h)*(A^2/(1-A^2)) =
      2*(Y-m)-(2*m-h)*(B^2/(1-B^2))) :
    h < 2*m := by
  have less : B^2/(1-B^2) < A^2/(1-A^2) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hB.trans hA)) (sub_pos.mpr hA)]
    linarith only [hB]
  by_contra! bad
  linarith only [contact,hX,mul_le_mul_of_nonpos_left less.le (sub_nonpos.mpr bad)]

/-- Express the drop along the first piece using its integral
and then bound the second derivative from below. -/
theorem ground_bound {m K α Z J L : ℝ}
    (hm : 0 < m) (hk : m < K) (ha : 0 < α) (ha' : α ≤ 2*m)
    (hJ : J/α ≤ Z) (hL : 1/2-m/3 ≤ L) (hL' : 0 ≤ L)
    (identity : 2*m*J=α+2*(K^2-m^2)*L) :
    1/(2*m)+(K^2-m^2)/(2*m^2)*(1/2-m/3) ≤ Z := by
  have hk' : 0 < K^2-m^2 := by nlinarith only [hm,hk]
  apply le_trans _ hJ
  have bound : α*(1/2-m/3) ≤ 2*m*L :=
    (mul_le_mul_of_nonneg_left hL ha.le).trans (mul_le_mul_of_nonneg_right ha' hL')
  field_simp
  linarith only [congrArg (· * m) identity,mul_le_mul_of_nonneg_left bound hk'.le]

theorem strict_ground {m K Z : ℝ}
    (hm : 0 < m) (hm' : m < 1) (hk : m < K)
    (lower : 1/(2*m)+(K^2-m^2)/(2*m^2)*(1/2-m/3) ≤ Z) :
    1/(2*m) < Z ∧ (3*m/2 < K → m < 27/50 → 1/(2*m)+1/5 < Z) := by
  have hk' : 0 < K^2-m^2 := by nlinarith only [hm,hk]
  have pos : 0 < 1/2-m/3 := by linarith only [hm']
  refine ⟨(lt_add_of_pos_right _ (by positivity)).trans_le lower,?_⟩
  intro h h'
  have h₁ : (5:ℝ)/8 < (K^2-m^2)/(2*m^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hm,h]
  have h₂ : (8:ℝ)/25 < 1/2-m/3 := by linarith only [h']
  linarith only [lower,mul_lt_mul h₁ h₂.le (by norm_num : (0:ℝ) < 8/25)
    (by positivity : 0 ≤ (K^2-m^2)/(2*m^2))]

/-- Initial-segment average of a decreasing logarithmic slope.
The integral identity is the integrated equation for f squared. -/
theorem first_segment {f p : ℝ → ℝ} (hf : Continuous f) (hp : Continuous p)
    (mono : AntitoneOn p (Icc (0:ℝ) 1))
    (drop : ∀ v ∈ Icc (0:ℝ) 1, (∫ x in (0:ℝ)..v, p x*f x^2) = 1-f v^2)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-f 1^2)*(∫ x in (0:ℝ)..v, f x^2) ≤ (1-f v^2)*(∫ x in (0:ℝ)..1, f x^2) := by
  let g := fun x => f x^2
  have hg : Continuous g := hf.pow 2
  have hi : Continuous (fun x => p x*f x^2) := hp.mul hg
  have h₁ := intervalIntegral.integral_mono_on hv.1
    ((hg.intervalIntegrable (μ := volume) _ _).const_mul (p v)) (hi.intervalIntegrable (μ := volume) _ _)
    (fun x hx => mul_le_mul_of_nonneg_right
      (mono ⟨hx.1,hx.2.trans hv.2⟩ hv hx.2) (sq_nonneg _))
  have h₂ := intervalIntegral.integral_mono_on hv.2 (hi.intervalIntegrable (μ := volume) _ _)
    ((hg.intervalIntegrable (μ := volume) _ _).const_mul (p v))
    (fun x hx => mul_le_mul_of_nonneg_right
      (mono hv ⟨hv.1.trans hx.1,hx.2⟩ hx.1) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul,drop v hv] at h₁
  rw [intervalIntegral.integral_const_mul] at h₂
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 v) (hi.intervalIntegrable (μ := volume) v 1)
  rw [drop v hv,drop 1 (right_mem_Icc.mpr zero_le_one)] at e
  have b := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 v) (hg.intervalIntegrable (μ := volume) v 1)
  have hv₀ : 0 ≤ ∫ x in (0:ℝ)..v, g x :=
    intervalIntegral.integral_nonneg hv.1 fun x _ => sq_nonneg _
  have hv₁ : 0 ≤ ∫ x in v..(1:ℝ), g x :=
    intervalIntegral.integral_nonneg hv.2 fun x _ => sq_nonneg _
  change (1-f 1^2)*(∫ x in (0:ℝ)..v, g x) ≤ (1-f v^2)*(∫ x in (0:ℝ)..1, g x)
  rw [← b]
  linarith only [congrArg (· * (∫ x in (0:ℝ)..v, g x)) e,
    mul_le_mul_of_nonneg_right h₁ hv₁,mul_le_mul_of_nonneg_right h₂ hv₀]

/-- The curvature integral dominates the entire first piece. -/
theorem integral_ground {f g : ℝ → ℝ} {α I Z : ℝ} (ha : 0 < α) (hi : 0 < I)
    (hf : Continuous f) (hg : Continuous g)
    (total : (∫ x in (0:ℝ)..1, f x^2) ≤ I)
    (average : ∀ v ∈ Icc (0:ℝ) 1, α*(∫ x in (0:ℝ)..v, f x^2) ≤
      (1-f v^2)*(∫ x in (0:ℝ)..1, f x^2))
    (bound : ∀ v ∈ Icc (0:ℝ) 1, f v^2 ≤ 1)
    (identity : ∀ v ∈ Icc (0:ℝ) 1,
      I*f v^2*g v = -I + α*(∫ x in (0:ℝ)..v, f x^2))
    (curvature : (∫ x in (0:ℝ)..1, f x^2*g x^2) ≤ α*Z) :
    (∫ x in (0:ℝ)..1, f x^2)/α ≤ Z := by
  rw [div_le_iff₀ ha,mul_comm Z]
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    ((hf.pow 2).intervalIntegrable _ _)
    (((hf.pow 2).mul (hg.pow 2)).intervalIntegrable _ _) ?_) curvature
  intro x hx
  have h := (average x hx).trans (mul_le_mul_of_nonneg_left total
    (sub_nonneg.mpr (bound x hx)))
  by_cases hzero : f x = 0
  · simp [hzero]
  have hneg : g x ≤ -1 := by
    apply le_of_mul_le_mul_left _ (show 0 < I*f x^2 by positivity)
    linarith only [h,identity x hx]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hneg])

/-- The sign test after clearing precisely the positive factors of
the upper curvature. The integer expansion treats the last hypothesis. -/
theorem phase_bound {m h s A u Y V L D C Z e : ℝ}
    (hm : 0 < m) (hV : 0 < V) (hL : 0 < L) (hD : 0 < D)
    (hv : V=A+2*m*u)
    (phase : Z=u/V+(s*u+(h-m)*Y)/L-C/(2*L*D^2))
    (certificate : 0 ≤ (5*(A*L-2*m*V*(s*u+(h-m)*Y))+2*e*m*V*L)*D^2+5*m*V*C) :
    Z ≤ 1/(2*m)+e/5 := by
  rw [phase]
  field_simp
  linarith only [certificate,congrArg (fun x => 5*x*L*D^2) hv]

/-- At a stationary point of the mass transfer the actual second
derivative of the objective is positive. -/
theorem exclude_endpoint_pair {d₁ d₂ q₁ q₂ low high c : ℝ}
    (stationary : d₂=c*d₁) (hd : d₂ < 0)
    (ground : q₁=2*d₁*low) (upper : q₂=2*d₂*high)
    (gap : high < low) : 0 < q₂-c*q₁ := by
  rw [ground,upper]
  linarith only [congrArg (fun d => d*low) stationary,mul_lt_mul_of_neg_left gap hd]

/-- The trigonometric variable for the certificate lies in its
claimed box. The two elementary comparisons are assumed here. -/
theorem phase_box {s X d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    (lo : 1-s^2/2 ≤ X) (hi : X ≤ 1-s^2/3) (link : z^2=1-X)
    (period : π/2 < d*s) :
    2 ≤ s^2/z^2 ∧ s^2/z^2 ≤ 3 ∧ 9/10 < d*z := by
  refine ⟨(le_div_iff₀ (sq_pos_of_pos hz)).mpr (by linarith only [lo,link]),
    (div_le_iff₀ (sq_pos_of_pos hz)).mpr (by linarith only [hi,link]),?_⟩
  have h : 1.57 < d*s := by linarith only [pi_gt_d2,period]
  have h₁ : 1.57^2 < (d*s)^2 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_left (show s^2 ≤ 3*z^2 by linarith only [link,hi])
    (sq_nonneg d)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [h₁,h₂]

private theorem first_trig {t : ℝ} (ht : 0 < t) (hp : t < π/2) :
    0 ≤ sin t-t*cos t := by
  let f := fun x => sin x-x*cos x
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
    have hd := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
    have de : deriv f x = cos x - (1*cos x+x*(-sin x)) := hd.deriv
    rw [de]
    linarith only [mul_pos hx.1 hs]
  simpa [f] using hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le

theorem trig_domain {t : ℝ} (ht : 0 < t) (hp : t < π/2) :
    1-t^2/2 ≤ t*cos t/sin t ∧ t*cos t/sin t ≤ 1-t^2/3 := by
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hp⟩)
  constructor
  · apply one_sub_sq_div_two_le_cos.trans
    rw [le_div_iff₀ hs,mul_comm t]
    exact mul_le_mul_of_nonneg_left (sin_le ht.le) hc.le
  let f := fun x => (1-x^2/3)*sin x-x*cos x
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have h := first_trig hx.1 (hx.2.trans hp)
    have hd := (((hasDerivAt_const x (1:ℝ)).sub
      (((hasDerivAt_id' x).pow 2).div_const 3)).mul (hasDerivAt_sin x)).sub
      ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
    have de : deriv f x = (0-2*x*1/3)*sin x+(1-x^2/3)*cos x -
        (1*cos x+x*(-sin x)) := by
      simpa only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,show (2:ℕ)-1=1 from rfl,pow_one,Nat.cast_ofNat] using hd.deriv
    rw [de]
    linarith only [mul_nonneg hx.1.le h]
  rw [div_le_iff₀ hs]
  have h : 0 ≤ f t := by
    simpa [f] using hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  exact sub_nonneg.mp h

theorem mass_domain {K m : ℝ} (hk : 0 < K) (hm : K*tanh K < m)
    (large : 3*m/2 < K) : m < 27/50 := by
  have ht : tanh K < 2/3 := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hm,large]
  rw [tanh_eq_sinh_div_cosh,div_lt_iff₀ (cosh_pos K),sinh_eq,cosh_eq] at ht
  have e : exp (K+K) < 5 := by
    have h := mul_lt_mul_of_pos_right ht (exp_pos K)
    rw [exp_add]
    linarith only [h,show exp (-K)*exp K = 1 by rw [← exp_add,neg_add_cancel,exp_zero]]
  have b : 5 < exp (1.62:ℝ) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.62) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [exp_lt_exp.mp (e.trans b),large]

end Spectral.Attractive
