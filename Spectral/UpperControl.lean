import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The negative support at an upper coupled level. These lemmas
verify the local contact criteria, the midpoint equation and the
transition coefficient using the two level variations. -/

noncomputable section
namespace Spectral.UpperControl

theorem midpoint_equation {x t ρ b k : ℝ} (hx : 0 < x)
    (hρ : 0 ≤ ρ) (hk : 0 < k) :
    x = t + x*ρ*b/(1+x*ρ*k) ↔
    ρ*k*x^2 + (1-ρ*b-t*ρ*k)*x = t := by
  rw [← sub_eq_iff_eq_add',eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem midpoint_unique {x y t ρ b k : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hρ : 0 ≤ ρ) (hk : 0 < k)
    (fx : x = t+x*ρ*b/(1+x*ρ*k)) (fy : y = t+y*ρ*b/(1+y*ρ*k)) :
    x = y := by
  have h₁ := (midpoint_equation hx hρ hk).mp fx
  have h₂ := (midpoint_equation hy hρ hk).mp fy
  have he : (x-y)*(ρ*k*x*y+t) = 0 := by
    linarith only [congrArg (fun u => u*y) h₁,congrArg (fun u => u*x) h₂]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

theorem point_loss {L H m d : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hd : 0 < d) (he : L*d+m*H = 0) : H < 0 := by
  by_contra! h
  linarith only [he,mul_pos hL hd,mul_nonneg hm.le h]

theorem critical_selection {h a k : ℝ} (hK : 0 < k) (hc : h = a*k) :
    h < 0 ↔ a < 0 := by
  rw [hc]
  rw [← zero_mul k, mul_lt_mul_iff_left₀ hK, zero_mul]

theorem coefficient {t₀ t₁ b₀ b₁ e k : ℝ}
    (hb : (t₁-t₀)*k = b₀-b₁) :
    (2*b₁-2*t₁*k) - ((1-e)*(b₀-b₁)+(2*b₀-2*t₀*k)) =
      -(5-e)*(b₀-b₁) := by
  linarith only [hb]

theorem sign_at_ratio {α β c d : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hd : 0 < d) :
    0 < β^2*d-(β/α)*α^2*c ↔ c/d < β/α := by
  rw [div_lt_div_iff₀ hd hα]
  field_simp
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (show β*(α*c) < β*(β*d) by linarith only [h]) hβ.le
  · intro h
    linarith only [mul_lt_mul_of_pos_left h hβ]

theorem antiperiodic_ratio {r c : ℝ} (hr : 1 < r) (hc : 0 < c) :
    (r+c)*(1-c) < (r-c)*(1+c) := by
  linarith only [mul_pos (sub_pos.mpr hr) hc]

theorem antiperiodic_gap {r c s : ℝ} (hc : 0 < c)
    (he : c^2+s^2 = 1) :
    (r-c)^2*(1+c) < (r+c)^2*(1-c) ↔ (r-1)^2 < s^2 := by
  conv_lhs => rw [← sub_pos]
  conv_rhs => rw [← sub_pos]
  have h : (r+c)^2*(1-c)-(r-c)^2*(1+c) =
      2*c*(s^2-(r-1)^2) := by
    linarith only [congrArg (fun t => c*t) he]
  rw [h,mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < 2*c)]

theorem gap_at_fixed_cost {x y c d k : ℝ}
    (hx : k*x = 1-c) (hy : k*y = 1-d) :
    y*(1+d)-x*(1+c) = (y-x)*(c+d) := by
  linarith only [congrArg (fun t => y*t) hx,congrArg (fun t => x*t) hy]

theorem gain_by_spreading {w l h m : ℝ}
    (hl : 0 < l) (hw : w*l = -m*h) :
    -(l*w^2+2*m*w*h)/12 = m^2*h^2/(12*l) := by
  field_simp
  linarith only [sq_nonneg (w*l+m*h),congrArg (fun t : ℝ => (t+m*h)^2) hw]

end Spectral.UpperControl
