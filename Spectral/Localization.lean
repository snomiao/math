import Spectral.Windows

/-! Uniform approximation of a finite signed form by smooth weights
within a prescribed open interval, with control of variation. -/
noncomputable section
open Set Real MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def inside (l r : Point) (W : Density) := ∀ x : Point, x ≤ l ∨ r ≤ x → W x = 0
def close (Q T : Space → ℝ) (ε : ℝ) := ∀ u, |Q u - T u| ≤ ε*⟪u,u⟫_ℝ
def approximable (a : ℝ) (l r : Point) (Q : Space → ℝ) (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ V, smoothCore V ∧ inside l r V ∧ variation V ≤ C ∧ close (form a V) Q ε

variable {a b c d C D ε : ℝ} {l r s t : Point} {Q T : Space → ℝ}

theorem approximable.enlarge (h : approximable a l r Q C) (hl : s ≤ l) (hr : r ≤ t)
    (hc : C ≤ D) : approximable a s t Q D := by
  intro ε he
  obtain ⟨V,hv,hi,hh,hq⟩ := h ε he
  exact ⟨V,hv,fun x hx => hi x (hx.imp (fun f => f.trans hl) (fun f => hr.trans f)),
    hh.trans hc,hq⟩

theorem approximable.zero (a : ℝ) (l r : Point) : approximable a l r (fun _ => 0) 0 := by
  intro ε he
  refine ⟨0,by simpa using core_one.smul 0,fun _ _ => rfl,by simp [variation],?_⟩
  intro u
  simpa [form,test] using mul_nonneg he.le (real_inner_self_nonneg (x := u))

theorem approximable.combine (ha : 0 < a) (h : approximable a l r Q C)
    (ht : approximable a l r T D) (s t : ℝ) :
    approximable a l r (fun u => s*Q u + t*T u) (|s| * C+|t| * D) := by
  intro ε he
  let δ := ε/(|s|+|t|+1)
  have hden : 0 < |s|+|t|+1 := by positivity
  have hd : 0 < δ := div_pos he hden
  obtain ⟨V,hv,hi,hc,hq⟩ := h δ hd
  obtain ⟨W,hw,hj,hb,ht'⟩ := ht δ hd
  refine ⟨s • V + t • W,(hv.smul _).add (hw.smul _),?_,?_,?_⟩
  · intro x hx
    change s*V x+t*W x = 0
    rw [hi _ hx,hj _ hx,mul_zero,mul_zero,zero_add]
  · exact (variation_lin _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  · intro u
    have eq : form a (s • V + t • W) u - (s*Q u+t*T u) =
        s*(form a V u-Q u)+t*(form a W u-T u) := by
      unfold form
      rw [test_affine (continuous_vector ha)]
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hq u) (abs_nonneg s))
      (mul_le_mul_of_nonneg_left (ht' u) (abs_nonneg t))).trans ?_
    rw [← add_mul,← mul_assoc]
    have hm : (|s|+|t|)*δ ≤ ε := by
      have hh : (|s|+|t|+1)*δ = ε := mul_div_cancel₀ _ hden.ne'
      linarith only [hh,hd]
    exact mul_le_mul_of_nonneg_right hm real_inner_self_nonneg

theorem approximable.plus (ha : 0 < a) (h : approximable a l r Q C)
    (ht : approximable a l r T D) :
    approximable a l r (fun u => Q u + T u) (C+D) := by
  simpa using h.combine ha ht 1 1

theorem approximable.scale (ha : 0 < a) (h : approximable a l r Q C) (s : ℝ) :
    approximable a l r (fun u => s*Q u) (|s| * C) := by
  simpa using h.combine ha (approximable.zero a l r) s 0

theorem approximable.point (ha : 0 < a) {x : Point} (hl : l < x) (hr : x < r) :
    approximable a l r (fun u => coordinate a u x^2) (exp (a*x)^2) := by
  intro ε he
  have hx := l.property.1.trans_lt (show l.val < x.val from hl)
  have hx' := (show x.val < r.val from hr).trans_le r.property.2
  let b := exp (a*x)
  let d := min (x.val-l.val) (r.val-x.val)
  have hd : 0 < d := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  obtain ⟨W,hw,ht⟩ := packet (continuous_vector ha) hx hx' hd (b • vector a x) (b := b)
    (ε := ε) (by simpa using he)
  refine ⟨b^2 • W,hw.regular.smul _,?_,?_,?_⟩
  · intro y hy
    have hxy : d ≤ dist y x := by
      rw [Subtype.dist_eq,Real.dist_eq]
      rcases hy with hy|hy
      · rw [abs_sub_comm]
        exact (min_le_left _ _).trans ((sub_le_sub_left (show y.val ≤ l.val from hy) _).trans (le_abs_self _))
      · exact (min_le_right _ _).trans ((sub_le_sub_right (show r.val ≤ y.val from hy) _).trans (le_abs_self _))
    change b^2 * W y = 0
    rw [hw.zero y hxy,mul_zero]
  · have hv := variation_lin W W (b^2) 0
    simpa only [zero_smul,add_zero,abs_sq,variation_of_nonneg hw.nonneg,hw.unit,
      mul_one,abs_zero] using hv
  · intro u
    have hi : form a (b^2 • W) u = b^2*form a W u := by
      simpa [form] using test_affine (continuous_vector ha) W W (b^2) 0 u
    rw [hi]
    have h₁ := ht u
    rw [real_inner_smul_right] at h₁
    exact h₁

end Spectral.Dirichlet
