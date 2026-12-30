import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Density in mass coordinates for a single positive peak.
The free peak uses a centered logistic quantile. -/

noncomputable section
open Real MeasureTheory Filter
namespace Spectral.RobinLayer

def profile (m L c β s : ℝ) : ℝ := (m-s)*(L+c*s)/β

theorem endpoint {m A T b U V M H B : ℝ} (hm : 0 < m) (ha : 0 < A)
    (ht : 1 < T) (hM : M = V^2-U^2) (hH : H = T*V^2-U^2)
    (hB : B = (T*m*A-b)*V^2-(m*A-b)*U^2)
    (side : 0 ≤ (T*m*A-b)^2*V^2/T - (m*A-b)^2*U^2 - b^2*(V^2/T-U^2)) :
    0 ≤ m*(A*H)-2*b*M ∧ m*(A*H)-2*b*M+A*H*m=2*B := by
  subst M H B
  constructor
  · have ht' : 0 < T := by linarith
    apply nonneg_of_mul_nonneg_right _ (mul_pos hm ha)
    field_simp at side
    apply nonneg_of_mul_nonneg_left _ ht'
    linarith only [side]
  · ring

theorem affine_positive {m L c s : ℝ} (hl : 0 ≤ L) (he : 0 < L+c*m)
    (hs : 0 < s) (ht : s < m) : 0 < L+c*s := by
  apply pos_of_mul_pos_left _ (hs.trans ht).le
  linarith only [mul_pos he hs, mul_nonneg hl (sub_pos.mpr ht).le]

theorem profile_positive {m L c β s : ℝ} (hb : 0 < β)
    (hl : 0 ≤ L) (he : 0 < L+c*m) (hs : 0 < s) (ht : s < m) :
    0 < profile m L c β s :=
  div_pos (mul_pos (sub_pos.mpr ht) (affine_positive hl he hs ht)) hb

theorem profile_derivative (m L c β s : ℝ) :
    HasDerivAt (profile m L c β) ((m*c-L-2*c*s)/β) s := by
  unfold profile
  convert (((hasDerivAt_id' s).const_sub m).mul
    (((hasDerivAt_id' s).const_mul c).const_add L)).div_const β using 1
  ring

theorem profile_right (m L c β : ℝ) : profile m L c β m = 0 := by
  simp [profile]

theorem logistic_quantile {m c β s : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hb : 0 < β) (hs : 0 < s) (ht : s < m) :
    HasDerivAt (fun x => β*log (x/(m-x))/(m*c)) (1/profile m 0 c β s) s := by
  have hr := sub_pos.mpr ht
  have d := (hasDerivAt_id' s).div ((hasDerivAt_id' s).const_sub m) hr.ne'
  convert ((d.log (div_pos hs hr).ne').const_mul β).div_const (m*c) using 1
  simp only [profile,zero_add,Pi.div_apply]
  field_simp
  ring

theorem pinned_quantile {m L c β s : ℝ} (hl : 0 < L)
    (he : 0 < L+c*m) (hb : 0 < β) (hs : 0 < s) (ht : s < m) :
    HasDerivAt (fun x => β/(L+c*m) *
      (log (L+c*x) - log (m-x) + log m - log L)) (1/profile m L c β s) s := by
  have hr := sub_pos.mpr ht
  have hp := affine_positive hl.le he hs ht
  have d := ((((hasDerivAt_id' s).const_mul c).const_add L).log hp.ne').sub
    (((hasDerivAt_id' s).const_sub m).log hr.ne')
  convert (((d.add_const (log m)).sub_const (log L)).const_mul (β/(L+c*m))) using 1
  unfold profile
  have hp' : 0 < L+s*c := by rwa [mul_comm s c]
  have he' : 0 < L+m*c := by rwa [mul_comm m c]
  field_simp [he.ne',hp.ne',hp'.ne',he'.ne']
  ring

/-- The quantile derivative gives the same integrated spectral
cost per unit mass for pinned and freely located peaks. -/
theorem linear_cost {m L c β : ℝ} {Q : ℝ → ℝ}
    (hm : 0 < m) (hl : 0 ≤ L) (he : 0 < L+c*m) (hb : 0 < β)
    (hd : ∀ s ∈ Set.Ioo 0 m, HasDerivAt Q (1/profile m L c β s) s) :
    (∫ s in (0:ℝ)..m, (m-s)*(L+c*s)*deriv Q s) = β*m := by
  calc
    _ = ∫ _ in (0:ℝ)..m, β := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(show ∀ᵐ s : ℝ, s ≠ m by rw [ae_iff]; simp)] with s hne
      rw [Set.uIoc_of_le hm.le]
      intro hs
      have ht := lt_of_le_of_ne hs.2 hne
      have e := affine_positive hl he hs.1 ht
      have r := sub_pos.mpr ht
      rw [(hd s ⟨hs.1,ht⟩).deriv]
      unfold profile
      have e' : 0 < L+s*c := by rwa [mul_comm s c]
      field_simp [e.ne',e'.ne']
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]

/-- The entropy of a peak, including the linear cost in units
of β. This covers c unequal to zero, including a free peak. -/
theorem entropy {m L c β : ℝ} (hm : 0 < m) (hl : 0 ≤ L)
    (he : 0 < L+c*m) (hb : 0 < β) (hc : c ≠ 0) :
    m+(∫ s in (0:ℝ)..m, log (profile m L c β s)) =
      m*log (m/β)+((L+c*m)*(log (L+c*m)-1)-L*(log L-1))/c := by
  have f : IntervalIntegrable (fun s => log (m-s)) volume (0:ℝ) m := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := m) (b := 0)).comp_sub_left m
  have g : IntervalIntegrable (fun s => log (L+c*s)) volume (0:ℝ) m := by
    have a : IntervalIntegrable (fun s => log (L+s)) volume (0:ℝ) (c*m) := by
      simpa using (intervalIntegral.intervalIntegrable_log'
        (a := L) (b := c*m+L)).comp_add_left L
    simpa [hc] using a.comp_mul_left (c := c)
  have d : (∫ s in (0:ℝ)..m, log (profile m L c β s)) =
      ∫ s in (0:ℝ)..m, log (m-s)+log (L+c*s)-log β := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(show ∀ᵐ s : ℝ, s ≠ m by rw [ae_iff]; simp)] with s hne
    rw [Set.uIoc_of_le hm.le]
    intro hs
    have ht := lt_of_le_of_ne hs.2 hne
    have e := affine_positive hl he hs.1 ht
    have r := sub_pos.mpr ht
    rw [profile,log_div (mul_pos r e).ne' hb.ne',log_mul r.ne' e.ne']
  rw [d,intervalIntegral.integral_sub (f.add g) intervalIntegrable_const,
    intervalIntegral.integral_add f g, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left log,
    intervalIntegral.integral_comp_add_mul log hc,sub_self,sub_zero,mul_zero,add_zero,
    integral_log,integral_log,smul_eq_mul,smul_eq_mul,log_div hm.ne' hb.ne']
  ring

/-- The integrand of the spread plus entropy cost is minimized
precisely by the reciprocal density in mass coordinates. -/
theorem minimum {m L c β s t : ℝ}
    (hb : 0 < β) (hl : 0 ≤ L) (he : 0 < L+c*m)
    (hs : 0 < s) (ht : s < m) (hp : 0 < t) :
    β*(1+log (profile m L c β s)) ≤ (m-s)*(L+c*s)*t - β*log t ∧
    (β*(1+log (profile m L c β s)) = (m-s)*(L+c*s)*t - β*log t ↔
      t=1/profile m L c β s) := by
  have h := profile_positive hb hl he hs ht
  have q := mul_pos h hp
  have e : β*profile m L c β s = (m-s)*(L+c*s) := by
    unfold profile
    field_simp
  rw [← e]
  constructor
  · have a := log_le_sub_one_of_pos q
    rw [log_mul h.ne' hp.ne'] at a
    linarith only [mul_le_mul_of_nonneg_left a hb.le]
  constructor
  · intro H
    by_contra hne
    have hn : profile m L c β s*t ≠ 1 := by
      intro eq
      exact hne ((eq_div_iff h.ne').mpr ((mul_comm _ _).trans eq))
    have a := log_lt_sub_one_of_pos q hn
    rw [log_mul h.ne' hp.ne'] at a
    linarith only [mul_lt_mul_of_pos_left a hb,H]
  · rintro rfl
    rw [one_div,log_inv, mul_assoc, mul_inv_cancel₀ h.ne']
    ring

/-- Identify the limiting dual parameters from saturation and the
two sign masses. -/
theorem dual_limits {M r γ k : ℝ} (hr : 0 < r)
    (hi : M-γ ≤ k) (lo : 1+γ ≤ k)
    (tight : M+r=γ*(1-r)+k*(1+r)) :
    γ=(M-1)/2 ∧ k=(1+M)/2 := by
  have hl := mul_le_mul_of_nonneg_right lo hr.le
  have eq : M-γ=k := by linarith
  have eq' : 1+γ=k := by
    apply mul_right_cancel₀ hr.ne'
    linarith
  constructor <;> linarith

/-- Differentiating the optimality condition along the mass quantile
cancels the large power and the unknown density. -/
theorem density_derivative {F Q w : ℝ → ℝ} {s D γ k ε : ℝ}
    (hk : 0 < k) (he : 0 < ε) (hw : 0 < w (Q s))
    (hF : HasDerivAt F D (Q s))
    (hQ : HasDerivAt Q (1/w (Q s)) s)
    (hp : γ < F (Q s))
    (power : ∀ᶠ r in nhds s, w (Q r) = ((F (Q r)-γ)/k)^(1/ε)) :
    HasDerivAt (fun r => ε*w (Q r)) (D/(F (Q s)-γ)) s := by
  have u := sub_pos.mpr hp
  have v := div_pos u hk
  have d := (((hF.comp s hQ).sub_const γ).div_const k).rpow_const
    (p := 1/ε) (Or.inl v.ne')
  have wq : HasDerivAt (fun r => w (Q r)) _ s :=
    d.congr_of_eventuallyEq power
  convert wq.const_mul ε using 1
  simp only [Function.comp_apply]
  rw [Real.rpow_sub v,Real.rpow_one,←power.self_of_nhds]
  field_simp

end Spectral.RobinLayer
