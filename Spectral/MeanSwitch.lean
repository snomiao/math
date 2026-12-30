import Spectral.SwitchCut
import Spectral.SwitchTrace

/-! The gap under a varying mean. The first lemmas deal with the
parameters of a critical cell, supplied by its matching equations.
The last lemma exhibits strict improvement by addition of a small
negative mass at a zero of the target mode. -/

noncomputable section
namespace Spectral.MeanSwitch

variable {a b j x k w s m μ : ℝ}

/-- The value of the ground test at a terminal mass determines the
additional factor in the stationarity test. -/
theorem critical_match (hx : 0 < x) (hk : 1 ≤ k)
    (hw : (1-x^2)*j*w = (k+x)^2-(1-x^2)*j)
    (ht : x < 1)
    (ha : (1-a)*w*(1-x^2) = 1+k*x)
    (hs : (1+s)*a = 1-j*x/(k+x)) :
    s*a*w = 1+j*x/(k+x) := by
  have hf : 0 < k+x := by linarith
  have he : 0 < 1-x^2 := by nlinarith
  field_simp at hs ⊢
  apply mul_left_cancel₀ he.ne'
  linarith only [congrArg (fun t => w*(1-x^2)*t) hs,
    congrArg (fun t => (k+x)*t) ha, congrArg (fun t => x*t) hw]

theorem terminal_bound (hx : 0 < x) (hk : 1 ≤ k) (ht : x < 1)
    (hw : 0 < w) (hm : 1 ≤ m)
    (hw' : (1-x^2)*j*w ≤ (k+x)^2)
    (h : j*(x/(k+x)-(1-x^2)/(k+x)^2) < m-1) :
    1+j*x/(k+x) < m*(1+1/w) := by
  have hf : 0 < k+x := by linarith
  have hh : j*((1-x^2)/(k+x)^2) ≤ 1/w := by
    field_simp
    linarith only [hw']
  linarith only [h,hh,hm,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1/w),
    show j*x/(k+x) = j*(x/(k+x)) by ring]

theorem mass_bound (hw : 0 < w)
    (hsum : (1+s)*(a+b) ≤ s*a*(1+w))
    (h : s*a*w < m*(1+1/w)) :
    (1+s)*(a+b) < m*(1+1/w)^2 := by
  exact hsum.trans_lt (by
    convert mul_lt_mul_of_pos_right h (show 0 < 1+1/w by positivity) using 1 <;>
      field_simp
    ring)

/-- A fixed-norm critical cell with total scaled mass s*m.
If h is the added negative mass, c = 1+1/w, and μ is the
Dirichlet slope, the expression on the left is the upper bound
from the old target mode and the new ground state. -/
theorem trial_identity {h c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hh : 0 < h) (hm : 0 < m) (hs : 0 < s) :
    let d := m*(1+s)*(1+h/μ)+c*h
    (s-(1+s)*c*h/d)*(s*m+h*(c+h/μ)/(1+h/μ)) - s*(s*m) =
      h^2/d*(s*m*(1+s)/μ-c*(c+h/μ)/(1+h/μ)) := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  field_simp
  unfold d
  field_simp
  ring

/-- Gives arbitrarily small improving steps, with an explicit upper bound. -/
theorem add_at_zero {c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hm : 0 < m) (hs : 0 < s) (hcond : s*m*(1+s) < μ*c^2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      (s-(1+s)*c*h/(m*(1+s)*(1+h/μ)+c*h))*(s*m+h*(c+h/μ)/(1+h/μ)) <
        s*(s*m) := by
  have hd : 0 < s*m*(1+s) := by positivity
  refine ⟨μ*(μ*c^2-s*m*(1+s))/(s*m*(1+s)), ?_, ?_⟩
  · have := sub_pos.mpr hcond
    positivity
  intro h hh hl
  rw [lt_div_iff₀ hd] at hl
  have h₁ : s*m*(1+s)/μ < c*(c+h/μ)/(1+h/μ) := by
    field_simp
    linarith only [hl,show 0 < μ*c*h by positivity]
  rw [← sub_neg]
  rw [trial_identity hμ hc hh hm hs]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h₁)

/-- Assembling the local estimates.  a, b, μ, m, h are the two masses,
the terminal Dirichlet slope, the target pairing and the trial mass,
all multiplied by the free transfer coefficient.  The final two
hypotheses are the integrated mass inequality and slope comparison. -/
theorem interior_improvement {v D : ℝ}
    (hx : 0 < x) (hu : x < 1) (hk : 1 ≤ k)
    (hj : 0 < j) (hr : j ≤ 1)
    (hw : 0 < w) (hμ : 1 ≤ μ) (hm : 0 < m) (hs : 0 < s)
    (hv : 0 ≤ v) (hcut : v*(k+x) ≤ x)
    (hcap : μ^2 ≤ 1+j*(1+v)/(1-v))
    (hangle : k^2 ≤ 1+j+(1-x^2)*μ^2/3)
    (he : D = (k+x)^2-(1-x^2)*j) (hd : (1+k*x)^2 ≤ D)
    (hw' : (1-x^2)*j*w = D)
    (ha : (1-a)*w*(1-x^2) = 1+k*x)
    (ht : (1+s)*a = 1-j*x/(k+x))
    (hstat : a+b = s*m)
    (hsum : (1+s)*(a+b) ≤ s*a*(1+w))
    (hmass : 2*x/k*(1-v)*(1+(1-x^2)*v/x^2)*(1+(1+j)*x^2/(3*k^2))
      ≤ (1+k*x)/D+x/(k+x))
    (hslope : j*x*(1-2*v)/(k+x+k*x^2/3) ≤ μ-1) :
    let c := 1+1/w
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      (s-(1+s)*c*h/(m*(1+s)*(1+h/μ)+c*h))*(a+b+h*(c+h/μ)/(1+h/μ)) <
        s*(a+b) := by
  have hp : 0 < k := by linarith
  have hz : 0 < 1-x^2 := by nlinarith
  have h₁ : μ^2 ≤ (1+j)*(1+x) := by
    have hg : 0 < 1-v := by nlinarith
    have hc : j*(1+v)/(1-v) ≤ j*(1+2*x) := by
      field_simp
      linarith only [hcut,mul_le_mul_of_nonneg_left hk hv]
    linarith only [hcap,hc,mul_le_mul_of_nonneg_left hr hx.le]
  have h₂ : k^2 ≤ (1+j)*(1+(1-x^2)*(1+x)/3) := by
    linarith only [hangle,mul_le_mul_of_nonneg_left h₁ hz.le]
  have ht' := SwitchCut.cut_bound hx hu hk hj.le hr h₂ he hd hv hcut hmass
  have hk' := (SwitchCut.scale_bound hx.le hk hj.le hr h₂).2.1
  have h₃ := SwitchTrace.slope_bound hx ht'.le hp hk' hj hcut hslope
  have h₄ : (1-x^2)*j*w ≤ (k+x)^2 := by
    linarith only [hw',he,mul_pos hz hj]
  have h₅ := terminal_bound hx hk hu hw hμ h₄ h₃
  have h₆ := critical_match hx hk (hw'.trans he) hu ha ht
  have h₇ := mass_bound hw hsum (h₆.trans_lt h₅)
  intro c
  rw [hstat]
  exact add_at_zero (by linarith : 0 < μ) (show 0 < c by unfold c; positivity)
    hm hs (by unfold c; linarith only [h₇,congrArg (fun t => (1+s)*t) hstat])

end Spectral.MeanSwitch
