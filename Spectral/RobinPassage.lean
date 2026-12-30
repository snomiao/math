import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dirichlet comparison for the radial equation on the negative
part of a signed Robin weight. -/

open Set Filter Real
open scoped Topology
noncomputable section

namespace Spectral.RobinPassage

theorem at_max {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hx
  have m := isLocalMin_of_deriv_deriv_pos hx h.deriv_eq_zero hc
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h,m] with z h₁ h₂
    exact le_antisymm h₁ h₂
  have eq' : deriv f =ᶠ[𝓝 x] deriv (fun _ => f x) := eq.deriv
  have t := eq'.deriv_eq
  simp at t
  exact hx.ne' t

/-- Values and two classical derivatives on the open interval.
The comparison principle only needs continuity at the ends. -/
structure Arc (u v w : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  first : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x) x
  second : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (w x) x

variable {u v w f g h : ℝ → ℝ}

theorem subtract (hu : Arc u v w) (hf : Arc f g h) :
    Arc (u-f) (v-g) (w-h) :=
  ⟨hu.cont.sub hf.cont,fun x hx => (hu.first x hx).sub (hf.first x hx),
    fun x hx => (hu.second x hx).sub (hf.second x hx)⟩

theorem upper_bound (hu : Arc u v w) {A : ℝ} (hl : u 0 ≤ A) (hr : u 1 ≤ A)
    (test : ∀ x ∈ Ioo (0:ℝ) 1, v x = 0 → A < u x → 0 < w x) :
    ∀ x ∈ Icc (0:ℝ) 1, u x ≤ A := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hu.cont
  intro x hx
  refine le_trans (hm hx) ?_
  by_contra! hb
  have hi : t ∈ Ioo (0:ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · intro e
      exact hb.not_ge (e ▸ hl)
    · intro e
      exact hb.not_ge (e.symm ▸ hr)
  have hs := hm.isLocalMax (Icc_mem_nhds hi.1 hi.2)
  have eq : deriv u =ᶠ[𝓝 t] v := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
    exact (hu.first y hy).deriv
  have z := eq.eq_of_nhds.symm.trans hs.deriv_eq_zero
  have k := at_max hs (hu.first t hi).continuousAt
  rw [eq.deriv_eq,(hu.second t hi).deriv] at k
  exact (test t hi z hb).not_ge k

variable {ε : ℝ} {B : ℝ → ℝ → ℝ → ℝ}

theorem compare (hu : Arc u v w) (hf : Arc f g h)
    (hl : u 0 ≤ f 0) (hr : u 1 ≤ f 1) (he : 0 < ε)
    (hB : ∀ x ∈ Ioo (0:ℝ) 1, v x = g x → f x < u x →
      B x (f x) (ε*g x) < B x (u x) (ε*v x))
    (lo : ∀ x ∈ Ioo (0:ℝ) 1, B x (u x) (ε*v x) ≤ ε*w x)
    (hi : ∀ x ∈ Ioo (0:ℝ) 1, ε*h x ≤ B x (f x) (ε*g x)) :
    ∀ x ∈ Icc (0:ℝ) 1, u x ≤ f x := by
  have r := upper_bound (subtract hu hf) (A := 0) (sub_nonpos.mpr hl)
    (sub_nonpos.mpr hr)
  have t : ∀ x ∈ Ioo (0:ℝ) 1, (v-g) x = 0 → 0 < (u-f) x → 0 < (w-h) x := by
    intro x hx hz hp
    have c := hB x hx (sub_eq_zero.mp hz) (sub_pos.mp hp)
    have k := (hi x hx).trans_lt (c.trans_le (lo x hx))
    exact sub_pos.mpr (lt_of_mul_lt_mul_left k he.le)
  exact fun x hx => sub_nonpos.mp (r t x hx)

theorem unique (hu : Arc u v w) (hf : Arc f g h)
    (hl : u 0 = f 0) (hr : u 1 = f 1) (he : 0 < ε)
    {S : Set ℝ}
    (inS : ∀ x ∈ Ioo (0:ℝ) 1, u x ∈ S ∧ f x ∈ S)
    (hB : ∀ x ∈ Ioo (0:ℝ) 1, StrictMonoOn (fun z => B x z (ε*v x)) S)
    (eu : ∀ x ∈ Ioo (0:ℝ) 1, ε*w x = B x (u x) (ε*v x))
    (ef : ∀ x ∈ Ioo (0:ℝ) 1, ε*h x = B x (f x) (ε*g x)) :
    EqOn u f (Icc 0 1) := by
  intro x hx
  apply le_antisymm
  · apply compare hu hf hl.le hr.le he (B := B) _
      (fun y hy => (eu y hy).ge) (fun y hy => (ef y hy).le) x hx
    intro y hy heq hs
    rw [← heq]
    exact hB y hy (inS y hy).2 (inS y hy).1 hs
  · apply compare hf hu hl.ge hr.ge he (B := B) _
      (fun y hy => (ef y hy).ge) (fun y hy => (eu y hy).le) x hx
    intro y hy heq hs
    rw [heq]
    exact hB y hy (inS y hy).1 (inS y hy).2 hs

def layer (k x : ℝ) := exp (-k*x) + exp (k*(x-1))
def slope (k x : ℝ) := -k*exp (-k*x) + k*exp (k*(x-1))

theorem layer_bound {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    |slope k x| ≤ k*layer k x := by
  unfold slope layer
  rw [mul_add,neg_mul]
  exact (abs_le.mpr (by
    have a := mul_nonneg hk (exp_pos (-k*x)).le
    have b := mul_nonneg hk (exp_pos (k*(x-1))).le
    constructor <;> linarith only [a,b]))

theorem barrier_arc (D A k : ℝ) :
    Arc (fun x => D+A*layer k x) (fun x => A*slope k x)
        (fun x => A*(k^2*layer k x)) := by
  have h (x : ℝ) := ((hasDerivAt_id' x).const_mul (-k)).exp
  have j (x : ℝ) := (((hasDerivAt_id' x).sub_const 1).const_mul k).exp
  have s (x : ℝ) : HasDerivAt (layer k) (slope k x) x := by
    unfold layer slope
    convert (h x).add (j x) using 1
    ring
  have f (x : ℝ) := ((s x).const_mul A).const_add D
  refine ⟨(continuous_iff_continuousAt.mpr fun x => (f x).continuousAt).continuousOn,
    fun x _ => f x, ?_⟩
  intro x _
  unfold slope layer
  convert (((h x).const_mul (-k)).add ((j x).const_mul k)).const_mul A using 1
  ring

/-- Uniform exponential comparison in the presence of a drift term.
One can choose k proportional to the inverse square root of ε. -/
theorem linear_upper (hu : Arc u v w) {b c : ℝ → ℝ} {D A k : ℝ}
    (he : 0 < ε) (ha : 0 ≤ A) (hk : 0 ≤ k)
    (hl : u 0 ≤ D+A) (hr : u 1 ≤ D+A)
    (hc : ∀ x ∈ Ioo (0:ℝ) 1, 0 < c x ∧ ε*(k^2+|b x| *k) ≤ c x)
    (res : ∀ x ∈ Ioo (0:ℝ) 1, c x*(u x-D) ≤ ε*(w x-b x*v x)) :
    ∀ x ∈ Icc (0:ℝ) 1, u x ≤ D+A*layer k x := by
  have h0 : 1 ≤ layer k 0 := by
    unfold layer
    rw [mul_zero,exp_zero]
    exact le_add_of_nonneg_right (exp_pos _).le
  have h1 : 1 ≤ layer k 1 := by
    unfold layer
    rw [sub_self,mul_zero,exp_zero]
    exact le_add_of_nonneg_left (exp_pos _).le
  have left := hl.trans (add_le_add_left (le_mul_of_one_le_right ha h0) D)
  have right := hr.trans (add_le_add_left (le_mul_of_one_le_right ha h1) D)
  have up := upper_bound (subtract hu (barrier_arc D A k)) (A := 0)
    (sub_nonpos.mpr left) (sub_nonpos.mpr right)
  suffices ∀ x ∈ Ioo (0:ℝ) 1, v x - A*slope k x = 0 →
      0 < u x - (D+A*layer k x) → 0 < w x - A*(k^2*layer k x) from
    fun x hx => sub_nonpos.mp (up this x hx)
  intro x hx hzero hu
  have lb : 0 ≤ layer k x := add_nonneg (exp_pos _).le (exp_pos _).le
  have step := mul_le_mul_of_nonneg_right (hc x hx).2 (mul_nonneg ha lb)
  have bd : -(b x*slope k x) ≤ |b x| *(k*layer k x) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (layer_bound hk x) (abs_nonneg _)
  have t := mul_le_mul_of_nonneg_left bd (mul_nonneg he.le ha)
  have r := res x hx
  rw [sub_eq_zero.mp hzero] at r
  have strict := mul_pos (hc x hx).1 hu
  apply pos_of_mul_pos_right _ he.le
  linarith only [step,t,r,strict]

end Spectral.RobinPassage
