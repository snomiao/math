import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Displacement and value of a transverse crossing after loss of
equal masses. All inputs may vary along the same filter. -/

open Real Filter
open scoped Topology
noncomputable section
namespace Spectral.RobinMotion

def debit (e : ℝ) := e*log (1/e)/2

theorem debit_limits :
    Tendsto debit (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => debit e ^ 2 / e) (𝓝[>] 0) (𝓝 0) := by
  have t := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have u := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2)
  constructor
  · have h := t.neg.div_const 2
    simp only [neg_zero,zero_div,rpow_one] at h
    apply h.congr'
    filter_upwards with e
    simp only [debit,one_div,log_inv]
    ring
  · have h := (u.pow 2).div_const 4
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with e (he : (0:ℝ) < e)
    simp only [debit,one_div,log_inv,mul_pow]
    rw [← one_div (2:ℝ),← Real.sqrt_eq_rpow,sq_sqrt he.le]
    field_simp
    ring

theorem sign_loss {d r : ℝ} (h : d < 1) :
    (1-d)*(1-(r-d)/(1-d)) = 1-r ∧
    (1-d)*((r-d)/(1-d)) = r-d := by
  have hd := sub_pos.mpr h
  constructor
  · field_simp
    ring
  · field_simp

variable {ι : Type*} {l : Filter ι}

/-- Solve the limiting linear equations without any differentiability
assumption on the perturbation. -/
theorem solve {x y a b : ι → ℝ} {u v c d : ℝ}
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) (ne : u ≠ v)
    (h₁ : Tendsto (fun i => y i+a i*x i) l (𝓝 c))
    (h₂ : Tendsto (fun i => y i+b i*x i) l (𝓝 d)) :
    Tendsto x l (𝓝 ((c-d)/(u-v))) ∧
    Tendsto y l (𝓝 ((u*d-v*c)/(u-v))) := by
  have hn := sub_ne_zero.mpr ne
  have hx : Tendsto x l (𝓝 ((c-d)/(u-v))) := by
    apply ((h₁.sub h₂).div (ha.sub hb) hn).congr'
    filter_upwards [(ha.sub hb).eventually_ne hn] with i hi
    exact (div_eq_iff hi).mpr (by ring)
  refine ⟨hx, ?_⟩
  have s := h₁.sub (ha.mul hx)
  have eq : c-u*((c-d)/(u-v))=(u*d-v*c)/(u-v) := by field_simp; ring
  rw [eq] at s
  simpa using s

def shifted (r d : ℝ) := (r-d)/(1-d)

theorem secant {f : ℝ → ℝ} {a k : ℝ} {z d : ι → ℝ}
    (hf : HasDerivAt f (-k) a)
    (hz : Tendsto z l (𝓝 a)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => -dslope f a (z i)/(1-d i)^2) l (𝓝 k) := by
  have hm := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hz
  rw [dslope_same,hf.deriv] at hm
  simpa [Function.comp_def] using
    (hm.neg.div ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hd).pow 2) (by norm_num))

/-- Given the two expansions with the same loss d, passing back
from the adjusted mass to physical mass gives both corrections at
a switch. No rate for convergence of the mass needs to be assumed. -/
theorem crossing {f g : ℝ → ℝ} {a F k h c b : ℝ}
    {r y e d : ι → ℝ}
    (hf : HasDerivAt f (-k) a) (hg : HasDerivAt g (-h) a)
    (ef : f a = F) (eg : g a = F) (ne : k ≠ h)
    (hr : Tendsto r l (𝓝 a)) (hd : Tendsto d l (𝓝 0))
    (small : Tendsto (fun i => (d i)^2/e i) l (𝓝 0))
    (h₁ : Tendsto (fun i => (y i-f (shifted (r i) (d i))/(1-d i))/e i) l (𝓝 c))
    (h₂ : Tendsto (fun i => (y i-g (shifted (r i) (d i))/(1-d i))/e i) l (𝓝 b)) :
    Tendsto (fun i => (r i-a-(1-a)*d i)/e i) l (𝓝 ((c-b)/(k-h))) ∧
    Tendsto (fun i => (y i-F*(1+d i))/e i) l (𝓝 ((k*b-h*c)/(k-h))) := by
  let z := fun i => shifted (r i) (d i)
  let X := fun i => (r i-a-(1-a)*d i)/e i
  let Y := fun i => (y i-F/(1-d i))/e i
  have H : Tendsto (fun i => 1-d i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub hd)
  have Z : Tendsto z l (𝓝 a) := by
    simpa [z,shifted] using (hr.sub hd).div H one_ne_zero
  have step (u : ℝ → ℝ) (hu : u a = F) :
      (fun i => (y i-u (z i)/(1-d i))/e i) =ᶠ[l]
        (fun i => Y i + (-dslope u a (z i)/(1-d i)^2)*X i) := by
    filter_upwards [H.eventually_ne one_ne_zero] with i hi
    have hz := sub_smul_dslope u a (z i)
    rw [smul_eq_mul,hu] at hz
    rw [show u (z i) = (z i-a)*dslope u a (z i) + F by linarith only [hz]]
    dsimp only [z,shifted,X,Y]
    rw [div_eq_mul_inv _ (e i),div_eq_mul_inv _ (e i),div_eq_mul_inv _ (e i)]
    field_simp [hi]
    ring
  obtain ⟨hx,hy⟩ := solve (x := X) (y := Y) (secant hf Z hd) (secant hg Z hd) ne
    (h₁.congr' (step f ef)) (h₂.congr' (step g eg))
  refine ⟨hx, ?_⟩
  have t := hy.add ((small.const_mul F).div H one_ne_zero)
  simp only [mul_zero,zero_div,add_zero] at t
  apply t.congr'
  filter_upwards [H.eventually_ne one_ne_zero] with i hi
  simp only [Y,Pi.div_apply]
  simp only [div_eq_mul_inv]
  field_simp [hi]
  ring

end Spectral.RobinMotion
