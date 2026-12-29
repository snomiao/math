import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite-net proof of the spectral continuity step. The tests in the
application are squares of unit-energy vectors in the continuous-function
space. Their relative compactness is a separate analytic input. -/
open Filter Topology Set
namespace Spectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_tests {K : Set E} (hc : IsCompact K)
    (L : ℕ → E →L[ℝ] ℝ) {C : ℝ} (hp : 0 < C) (hC : ∀ n, ‖L n‖ ≤ C)
    (hw : ∀ x ∈ K, Tendsto (fun n => L n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |L n x| < ε := by
  obtain ⟨t,hsub,ht,hcov⟩ := hc.finite_cover_balls
    (show 0 < ε / 2 / C by positivity)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, ‖L n y‖ < ε/2 := by
    rw [eventually_all_finite ht]
    intro y hy
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hw y (hsub hy))
      (ε/2) (by positivity))
  filter_upwards [hev] with n hn x hx
  obtain ⟨y,h⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp h
  have hd : ‖x-y‖ < ε/2/C := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hxy
  have h₁ : ‖L n (x-y)‖ < ε/2 :=
    ((L n).le_opNorm (x-y)).trans_lt
      ((mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀' hp).mp hd))
  rw [← Real.norm_eq_abs]
  calc
    _ = ‖L n (x-y) + L n y‖ := by rw [map_sub,sub_add_cancel]
    _ ≤ ‖L n (x-y)‖ + ‖L n y‖ := norm_add_le _ _
    _ < ε := by linarith [hn y hy]

/-- A cut formulation of the supremum over admissible families of the
infimum on each family. It does not require the extrema to be attained. -/
def MaxMin {α : Type*} (S : Set (Set α)) (F : α → ℝ) (r : ℝ) : Prop :=
  (∀ b < r, ∃ V ∈ S, ∀ x ∈ V, b ≤ F x) ∧
  (∀ b > r, ∀ V ∈ S, ∃ x ∈ V, F x ≤ b)

theorem compare_maxmin {α : Type*} {S : Set (Set α)} {F G : α → ℝ} {r t ε : ℝ}
    (hf : MaxMin S F r) (hg : MaxMin S G t)
    (h : ∀ V ∈ S, ∀ x ∈ V, F x - G x ≤ ε) :
    r - t ≤ ε := by
  by_contra! hh
  let d := (r-t-ε)/3
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨V,hV,h₁⟩ := hf.1 (r-d) (by linarith)
  obtain ⟨x,hx,h₂⟩ := hg.2 (t+d) (by linarith) V hV
  have h₃ := h₁ x hx
  have h₄ := h V hV x hx
  unfold d at *
  linarith

theorem weak_maxmin {K : Set E} (hc : IsCompact K)
    {S : Set (Set E)} (tests : ∀ V ∈ S, V ⊆ K)
    (F : ℕ → E →L[ℝ] ℝ) (G : E →L[ℝ] ℝ) {C : ℝ} (hp : 0 < C)
    (hC : ∀ n, ‖F n - G‖ ≤ C)
    (hw : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    {r : ℕ → ℝ} {t : ℝ} (hf : ∀ n, MaxMin S (F n) (r n)) (hg : MaxMin S G t) :
    Tendsto r atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : ∀ x ∈ K, Tendsto (fun n => (F n - G) x) atTop (𝓝 0) := by
    intro x hx
    simpa only [ContinuousLinearMap.sub_apply,sub_self] using
      (hw x hx).sub (tendsto_const_nhds (x := G x))
  filter_upwards [compact_tests hc (fun n => F n-G) hp hC hz (half_pos hε)] with n hn
  simp only [ContinuousLinearMap.sub_apply] at hn
  have h₁ := compare_maxmin (hf n) hg (ε := ε/2)
    (fun V hV x hx => (abs_lt.mp (hn x (tests V hV hx))).2.le)
  have h₂ := compare_maxmin hg (hf n) (ε := ε/2)
    (fun V hV x hx => by linarith [(abs_lt.mp (hn x (tests V hV hx))).1])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Spectral
