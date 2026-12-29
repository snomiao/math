import Spectral.Dirichlet
import Spectral.Resolvent

/-! The Dirichlet Green solution as a rank-one correction of the
periodic solution. The derivative mismatch of the uncorrected trace
function is exactly one. -/
noncomputable section
open Real Set
namespace Spectral.Dirichlet
open Circle

def slope (a x : ℝ) := -sinh (a*(1/2-x))/(2*sinh (a/2))

theorem green_one (a : ℝ) : green a 1 = green a 0 := by
  simpa using green_flip a 0

theorem jump {a : ℝ} (ha : 0 < a) : slope a 1 - slope a 0 = 1 := by
  have hs : 0 < sinh (a/2) := sinh_pos_iff.mpr (by positivity)
  unfold slope
  rw [sub_zero,show a*(1/2) = a/2 by ring,show a*(1/2-1) = -(a/2) by ring,sinh_neg]
  field_simp
  ring

theorem green_system {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (green a) (slope a x) x ∧ HasDerivAt (slope a) (a^2*green a x) x := by
  have hi := ((hasDerivAt_id' x).const_sub (1/2)).const_mul a
  have hs : 0 < sinh (a/2) := sinh_pos_iff.mpr (by positivity)
  constructor
  · convert hi.cosh.div_const (2*a*sinh (a/2)) using 1
    unfold slope
    field_simp
  · convert hi.sinh.neg.div_const (2*sinh (a/2)) using 1
    unfold green
    field_simp

def dirODE (a : ℝ) (f u v : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u 1 = 0 ∧ ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt u (v x) x ∧ HasDerivAt v (a^2*u x - f x) x

def state (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  response a f x - (response a f 0/green a 0)*green a x

def speed (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  velocity a f x - (response a f 0/green a 0)*slope a x

theorem subtract_solution {a : ℝ} (ha : 0 < a) {f u v : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt u (v x) x ∧ HasDerivAt v (a^2*u x - f x) x) (d : ℝ) :
    HasDerivAt (fun y => u y - d*green a y) (v x - d*slope a x) x ∧
    HasDerivAt (fun y => v y - d*slope a y) (a^2*(u x-d*green a x) - f x) x := by
  obtain ⟨hg,hs⟩ := green_system ha x
  exact ⟨h.1.sub (hg.const_mul _),by
    convert h.2.sub (hs.const_mul d) using 1
    ring⟩

theorem state_solves {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    dirODE a f (state a f) (speed a f) := by
  obtain ⟨h,_,hd⟩ := response_solves ha hf
  refine ⟨?_,?_,fun x hx => subtract_solution ha (hd x hx) _⟩
  · rw [state,div_mul_cancel₀ _ (green_pos ha).ne',sub_self]
  · rw [state,green_one,← h,div_mul_cancel₀ _ (green_pos ha).ne',sub_self]

theorem state_unique {a : ℝ} (ha : 0 < a) {f u v : ℝ → ℝ} (hf : Continuous f)
    (h : dirODE a f u v) (x : Point) : state a f x = u x := by
  let d := v 1 - v 0
  have e : periodicODE a f (fun y => u y - d*green a y) (fun y => v y - d*slope a y) := by
    refine ⟨by simp only [green_one,h.1,h.2.1],?_,fun y hy => subtract_solution ha (h.2.2 y hy) d⟩
    dsimp only
    have hj := jump ha
    unfold d
    linear_combination (v 1-v 0)*hj
  have h₀ : response a f 0 = u 0 - d*green a 0 := response_unique ha hf e left
  have he : response a f 0 / green a 0 = -d := by
    rw [div_eq_iff (green_pos ha).ne',h₀,h.1]
    ring
  rw [state,he,response_unique ha hf e x]
  ring

end Spectral.Dirichlet
