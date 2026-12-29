import Spectral.Increments
import Spectral.PointApprox
import Spectral.Approx

/-! Arbitrarily long groups of almost equal reciprocal eigenvalues
from nonnegative smooth densities in the left half of the interval. -/
noncomputable section
open Set MeasureTheory Module Submodule
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

abbrev form (a : ℝ) (W : Density) : Space → ℝ := test (vector a) volume W

structure Cluster (a : ℝ) (k : ℕ) (δ : ℝ) (V : Density) (E : Submodule ℝ Space) : Prop where
  finite : FiniteDimensional ℝ E
  dim : finrank ℝ E = k
  regular : smoothCore V
  pos : ∀ y, 0 ≤ V y
  zero : ∀ y : Point, 1/2 ≤ y.val → V y = 0
  approx : Near (form a V) E 1 δ
  cutoff : ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧ ∀ u, kills a s u → u ∈ Eᗮ

theorem close_square {e z : Space} {δ : ℝ} (hd : 0 < δ) (hu : ‖e‖ = 1)
    (hz : ‖z-e‖ ≤ min 1 (δ/4)) : ‖z-e‖ * ‖z+e‖ < δ := by
  have hz₁ := hz.trans (min_le_left _ _)
  have hz₂ := hz.trans (min_le_right _ _)
  have hb : ‖z+e‖ ≤ 3 := by
    have h := norm_add_le (z-e) e
    rw [sub_add_cancel,hu] at h
    linarith [norm_add_le z e]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt (by linarith)

theorem empty_cluster (a : ℝ) {δ : ℝ} (hd : 0 < δ) : Cluster a 0 δ 0 ⊥ := by
  refine ⟨inferInstance,finrank_bot _ _,?_,fun _ => le_rfl,fun _ _ => rfl,?_,?_⟩
  · simpa using core_one.smul 0
  · intro v hv w hw
    rw [show v = 0 from hv]
    simpa [form,test] using mul_nonneg hd.le (real_inner_self_nonneg (x := w))
  · exact ⟨1/2,by norm_num,le_rfl,fun _ _ => by simp⟩

theorem clusters {a : ℝ} (ha : 0 < a) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ V E, Cluster a k δ V E := by
  induction k generalizing δ with
  | zero => exact ⟨_,_,empty_cluster a hd⟩
  | succ k ih =>
    obtain ⟨V,E,h⟩ := ih (half_pos hd)
    letI := h.finite
    obtain ⟨s,hs,hs',he⟩ := h.cutoff
    obtain ⟨x,e,b,hx,hsx,_,hu,hz,hk,ho⟩ := unit_increment ha hs (by linarith)
      (lt_min zero_lt_one (show 0 < δ/2/4 by positivity))
    have hv : e ∈ Eᗮ := he e hk
    have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have hhalf : x.val < 1/2 := hsx.trans_le hs'
    obtain ⟨W,hw,ht⟩ := packet (continuous_vector ha) hx (by linarith)
      (sub_pos.mpr hhalf) e (close_square (half_pos hd) hu hz)
    refine ⟨(1:ℝ) • V + b^2 • W,E ⊔ span ℝ {e},inferInstance,
      (enlarge_dim E hv hn).trans (by rw [h.dim]),
      (h.regular.smul 1).add (hw.regular.smul _),?_,?_,?_,?_⟩
    · intro y
      change 0 ≤ 1*V y+b^2*W y
      exact add_nonneg (by simpa using h.pos y) (mul_nonneg (sq_nonneg _) (hw.nonneg y))
    · intro y hy
      have hyx : 1/2-x.val ≤ dist y x := by
        rw [Subtype.dist_eq,Real.dist_eq]
        exact (sub_le_sub_right hy _).trans (le_abs_self _)
      change 1*V y + b^2*W y = 0
      rw [h.zero y hy,hw.zero y hyx]
      ring
    · have hh : Near (form a ((1:ℝ) • V+b^2 • W)) (E ⊔ span ℝ {e}) 1 (δ/2+δ/2) := by
        apply h.approx.enlarge hv hu
        intro u
        unfold form
        rw [test_affine (continuous_vector ha),one_mul,add_sub_add_left_eq_sub]
        exact ht u
      rwa [add_halves] at hh
    · refine ⟨x.val,hx,hhalf.le,fun u hkill => ?_⟩
      have h₁ : u ∈ Eᗮ := he u fun y hy => hkill y (hsx.le.trans hy)
      apply (mem_orthogonal' _ _).mpr
      intro v hmem
      obtain ⟨z,hz',w,hw',rfl⟩ := mem_sup.mp hmem
      obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw'
      rw [inner_add_right,(E.mem_orthogonal' _).mp h₁ z hz',real_inner_smul_right,
        ho u hkill,mul_zero,add_zero]

end Spectral.Dirichlet
