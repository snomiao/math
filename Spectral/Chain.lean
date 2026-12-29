import Spectral.BarrierCell
import Spectral.Localization

/-! Noninteracting cells on an arbitrary subinterval. The variation
budget is uniform as the coupling parameter tends to zero. -/
noncomputable section
open Set Real MeasureTheory Module Submodule
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

variable {a q : ℝ} {l r : Point}
namespace Four
variable (g : Four a l r)

def budget := (2*exp (a*g.y)^2+exp (a*g.x)^2+exp (a*g.z)^2)/g.h

theorem budget_pos : 0 < g.budget := by
  unfold budget
  exact div_pos (by positivity) g.pos

theorem approximate (ha : 0 < a) (hq : 0 ≤ q) (hu : q ≤ 1) :
    approximable a l r (g.atomic q) g.budget := by
  have h₁ := approximable.point ha g.lx (g.xy.trans g.yr)
  have h₂ := approximable.point ha g.ly g.yr
  have h₃ := approximable.point ha (g.ly.trans g.yz) g.zr
  have h := ((h₂.combine ha h₁ (2*q) (-1)).combine ha h₃ 1 (-1)).scale ha ((1-q)/g.h)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg,abs_one,abs_neg] at h
  refine h.enlarge le_rfl le_rfl ?_
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) g.pos.le),
    abs_of_nonneg (by positivity : 0 ≤ 2*q),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ g.pos.le
  refine (mul_le_of_le_one_left (by positivity) (by linarith : 1-q ≤ 1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (exp (a*g.y)))]

end Four

theorem chains (ha : 0 < a) (k : ℕ) (hl : l < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ∃ Q : Space → ℝ, Band a l r k q (q*(1-2*q^2)) Q ∧ approximable a l r Q C := by
  induction k generalizing r with
  | zero => exact ⟨0,le_rfl,fun _ _ _ => ⟨_,zero_band _ _ _ _ _,approximable.zero _ _ _⟩⟩
  | succ k ih =>
    obtain ⟨s,hls,hsr,_⟩ := mid_exists ha hl
    obtain ⟨C,hC,h⟩ := ih hls
    obtain ⟨g⟩ := four_exists ha hsr
    refine ⟨C+g.budget,add_nonneg hC g.budget_pos.le,?_⟩
    intro q hq hu
    obtain ⟨Q,hb,hv⟩ := h q hq hu
    have hw := g.approximate ha hq hu
    exact ⟨_,hb.push (g.cell ha hq hu) hls.le hsr.le,
      (hv.enlarge le_rfl hsr.le le_rfl).plus ha (hw.enlarge hls.le le_rfl le_rfl)⟩

theorem Band.control {k : ℕ} {d : ℝ} {Q : Space → ℝ} (h : Band a l r k q d Q)
    (hq : 0 ≤ q) (u : Space) : Q u ≤ q*⟪u,u⟫_ℝ := by
  obtain ⟨S,hS,hu⟩ := h.upper
  letI := hS.finite
  obtain ⟨v,hv,w,hw,rfl⟩ := exists_add_mem_mem_orthogonal (K := S) u
  refine (hu v hv w hw).trans (mul_le_mul_of_nonneg_left ?_ hq)
  have e := inner_right_of_mem_orthogonal hv hw
  simp only [inner_add_left,inner_add_right,real_inner_comm v w,e,add_zero,zero_add]
  exact le_add_of_nonneg_right real_inner_self_nonneg

theorem Band.outside {k : ℕ} {d : ℝ} {Q : Space → ℝ} (h : Band a l r k q d Q) :
    ∃ S, Window a l r S k ∧ ∀ u ∈ Sᗮ, Q u ≤ 0 := by
  obtain ⟨S,hS,hu⟩ := h.upper
  exact ⟨_,hS,fun u h => by simpa using hu 0 (zero_mem _) u h⟩

end Spectral.Dirichlet
