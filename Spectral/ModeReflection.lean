import Spectral.ModeSix
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-! The phase calculation at the fourth periodic index. The Fourier
recurrences supply the six inputs from ModeSix, the derivative along
the third harmonic and the eighth-degree term. This file verifies the
cancellations, the strict sign of the reduced phase curvature and the
selection by the phase derivative. -/
noncomputable section
open Set Spectral.ModeSix
namespace Spectral.ModeReflection

/-- Stationarity in the norm and the multiplier. -/
theorem saddle (H u v : ℝ) {x y : ℝ} (r : 2*H*x-y+u=0) (l : -x+v=0) :
    H*x^2-x*y+u*x+v*y = u*v+H*v^2 := by
  have e : x = v := by linarith only [l]
  subst x
  linarith only [congrArg (· * v) r]

/-- The shift of the share adds the positive term d²/(2K). -/
theorem optimum {K : ℝ} (hk : 0 < K) (d x : ℝ) :
    d^2/(2*K)-(-K*x^2/2+d*x) = (d-K*x)^2/(2*K) := by
  field_simp
  ring

/-- The two shifts cancel every dependence of the final second
phase coefficient on the leading share t. -/
theorem constant {K : ℝ} (hk : 0 < K) (u b B d f t : ℝ) :
    u*(f+d*t)+u^2*(b+B*t-K*t^2/2)+(d-u*(K*t-B))^2/(2*K) =
    u*f+u^2*b+(d+u*B)^2/(2*K) := by
  field_simp
  ring

theorem affine (α b B K d f drift t : ℝ) :
    f+d*t+α*((K*t-B)*t+2*(b+B*t-K*t^2/2))+drift*(K*t-B) =
      (f+2*α*b-drift*B)*(1-t)+(f+d+α*(2*b+B)+drift*(K-B))*t := by
  ring

def K (w : ℝ) := (Y w-X w-Z w)/2
def B (w : ℝ) := (Y w-2*Z w)/4
def α (w : ℝ) := -e₁ w/4
def drift (w : ℝ) := -2525485/710016-62495/236672*w
def eighth (w : ℝ) := -4652003732818474321/29361871657230336-65164802576559523/4194553093890048*w

def κ (w : ℝ) :=
  eighth w/4+α w*d₃ w/8+α w^2*(Z w/4)+((d₁ w-d₃ w)/8+α w*B w)^2/(2*K w)

def result (w : ℝ) :=
  (-937808005204222138997429749-94051950847706191578036311*w)/
    474896543361761147732410368

variable {w : ℝ}

theorem positive_width (hw : 0 < w) : 0 < B w ∧ B w < K w := by
  unfold B K X Y Z
  constructor <;> linarith only [hw]

theorem slopes (hw : 0 < w) (sq : w^2 = 105) :
    0 < d₃ w/8+α w*Z w/2-drift w*B w ∧
    d₁ w/8+α w*Y w/4+drift w*(K w-B w) < 0 := by
  unfold B K α X Y Z d₁ d₃ e₁ drift
  constructor <;> linarith only [sq,hw]

set_option maxHeartbeats 1200000 in
theorem exact_phase (hw : 0 < w) (sq : w^2 = 105) : κ w = result w := by
  obtain ⟨a,b⟩ := positive_width hw
  have h := a.trans b
  unfold κ
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff (by positivity)]
  unfold B K α X Y Z d₁ d₃ e₁ eighth result
  linarith only [sq,congrArg (· * w) sq,congrArg (· * w^2) sq]

theorem negative (hw : 0 < w) (sq : w^2 = 105) :
    -4005/1000 < κ w ∧ κ w < -4004/1000 := by
  have l : 102469/10000 < w := by
    by_contra! h
    nlinarith only [sq,hw,h]
  have u : w < 102470/10000 := by
    by_contra! h
    nlinarith only [sq,h]
  rw [exact_phase hw sq]
  unfold result
  constructor <;> linarith only [l,u]

/-- Between the two transition parameters the one remaining
optimization variable (cosine of the relative phase) has a
strictly interior, unique maximum. -/
theorem interior {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc (-1) 1)) (cg : ContinuousOn g (Icc (-1) 1))
    (der : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt f (g x) x)
    (anti : StrictAntiOn g (Icc (-1) 1))
    (left : 0 < g (-1)) (right : g 1 < 0) :
    ∃ x ∈ Ioo (-1:ℝ) 1, g x = 0 ∧
      ∀ y ∈ Icc (-1:ℝ) 1, y ≠ x → f y < f x := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1)
    cg (show (0:ℝ) ∈ Icc (g 1) (g (-1)) from ⟨right.le,left.le⟩)
  have l := hx.1.lt_of_ne (by intro eq; rw [eq,e] at left; exact left.false)
  have r := hx.2.lt_of_ne (by intro eq; rw [← eq,e] at right; exact right.false)
  have inc : StrictMonoOn f (Icc (-1) x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cf.mono (Icc_subset_Icc_right r.le))
    rw [interior_Icc]
    intro t ht
    have m : t ∈ Ioo (-1:ℝ) 1 := ⟨ht.1,ht.2.trans r⟩
    rw [(der t m).deriv]
    exact e.symm.trans_lt (anti (Ioo_subset_Icc_self m) hx ht.2)
  have dec : StrictAntiOn f (Icc x 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cf.mono (Icc_subset_Icc_left l.le))
    rw [interior_Icc]
    intro t ht
    have m : t ∈ Ioo (-1:ℝ) 1 := ⟨l.trans ht.1,ht.2⟩
    rw [(der t m).deriv]
    exact (anti hx (Ioo_subset_Icc_self m) ht.1).trans_eq e
  refine ⟨x,⟨l,r⟩,e,?_⟩
  intro y hy ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact inc ⟨hy.1,h.le⟩ (right_mem_Icc.mpr l.le) h
  · exact dec (left_mem_Icc.mpr r.le) ⟨h.le,hy.2⟩ h

end Spectral.ModeReflection
