import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! First relative corrections of the gap and ratio.
The real variables r and b are the nonnegative coordinates
on the quarter circle of mode mixtures. -/

noncomputable section
open Real
namespace Spectral.EdgePlace

def payoff (q H r b : ℝ) : ℝ :=
  (q-1)/4 - 1 + (q+1)/2*r - (q-1)/8*r^2 - H/2*(1-b)

/-- A supporting line to the disc gives the global scalar maximum
from its first order equation, including at H = 0. -/
theorem global {q H r b s t m : ℝ}
    (hn : r^2+b^2=1) (hs : s^2+t^2 ≤ 1) (hm : 0 ≤ m)
    (he : (q+1)/2 - (q-1)*r/4 = m*r) (hh : H/2 = m*b) :
    m/2*((s-r)^2+(t-b)^2) + (q-1)/8*(s-r)^2 ≤
      payoff q H r b-payoff q H s t := by
  unfold payoff
  linarith only [mul_le_mul_of_nonneg_left (hs.trans_eq hn.symm) hm,
    congrArg (fun x => x*(r-s)) he, congrArg (fun x => x*(b-t)) hh]

theorem cap {H s t : ℝ} (hs : s^2+t^2 ≤ 1) :
    payoff 1 H s t ≤ -1-H/2+Real.sqrt (1+H^2/4) := by
  let m := Real.sqrt (1+H^2/4)
  have hp : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have he : m^2 = 1+H^2/4 := Real.sq_sqrt (by positivity)
  have hn : (1/m)^2+(H/(2*m))^2=1 := by
    field_simp
    linarith
  have e := global (q:=1) hn hs hp.le
    (by field_simp; ring) (show H/2 = m*(H/(2*m)) by field_simp)
  have v : payoff 1 H (1/m) (H/(2*m)) = -1-H/2+m := by
    unfold payoff
    norm_num
    field_simp
    linarith only [he, congrArg (fun x => m*x) he]
  rw [v] at e
  change _ ≤ -1-H/2+m
  linarith only [e, mul_nonneg (half_pos hp).le (add_nonneg (sq_nonneg (s-1/m))
    (sq_nonneg (t-H/(2*m))))]

theorem half_phase {q r b : ℝ} (hq : 1 ≤ q) (hn : r^2+b^2 ≤ 1) :
    payoff q 0 r b ≤ 5*(q-1)/8 := by
  have hm : 0 ≤ (q+3)/4 := by linarith
  have e := global (q:=q) (H:=0) (r:=1) (b:=0) (by norm_num) hn hm
    (by ring) (by ring)
  unfold payoff at *
  linarith only [e, mul_nonneg (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2))
    (add_nonneg (sq_nonneg (r-1)) (sq_nonneg (b-0))),
    mul_nonneg (by linarith : 0 ≤ (q-1)/8) (sq_nonneg (r-1))]

end Spectral.EdgePlace
