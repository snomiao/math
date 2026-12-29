import Spectral.Density

/-! Mass, variation and testing along affine paths of continuous densities. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Circle

theorem mass_lin (V W : Density) (s t : ℝ) :
    mass (s • V + t • W) = s*mass V + t*mass W := by
  change (∫ x, s*V x + t*W x) = _
  rw [integral_add (point_integrable (continuous_const.mul V.continuous))
    (point_integrable (continuous_const.mul W.continuous)),integral_const_mul,integral_const_mul]
  rfl

theorem variation_lin (V W : Density) (s t : ℝ) :
    variation (s • V + t • W) ≤ |s| * variation V + |t| * variation W := by
  change (∫ x, |s*V x + t*W x|) ≤ _
  calc
    _ ≤ ∫ x, (|s| * |V x| + |t| * |W x|) := by
      apply integral_mono (point_integrable (by fun_prop)) (point_integrable (by fun_prop))
      intro x
      simpa only [abs_mul] using abs_add_le (s*V x) (t*W x)
    _ = _ := by
      rw [integral_add (point_integrable (by fun_prop)) (point_integrable (by fun_prop)),
        integral_const_mul,integral_const_mul]
      rfl

theorem variation_of_nonneg {W : Density} (h : ∀ x, 0 ≤ W x) : variation W = mass W := by
  unfold variation mass
  simp_rw [abs_of_nonneg (h _)]

theorem test_affine {K : Point → Space} (hc : Continuous K) (V W : Density)
    (s t : ℝ) (u : Space) :
    test K volume (s • V + t • W) u =
      s*test K volume V u + t*test K volume W u := by
  let F := fun x => ⟪u,K x⟫_ℝ^2
  have hf : Continuous F := (continuous_const.inner hc).pow 2
  change (∫ x, (s*V x + t*W x)*F x) = _
  simp_rw [add_mul,mul_assoc]
  rw [integral_add (point_integrable (continuous_const.mul (V.continuous.mul hf)))
    (point_integrable (continuous_const.mul (W.continuous.mul hf))),integral_const_mul,
    integral_const_mul]
  rfl

theorem test_lin {a : ℝ} (ha : 0 < a) (V W : Density) (s t : ℝ) (u : Space) :
    test (kernel a) volume (s • V + t • W) u =
      s*test (kernel a) volume V u + t*test (kernel a) volume W u :=
  test_affine (continuous_kernel ha) V W s t u

def mix (V W : Density) (t : ℝ) := (1-t) • V + t • W

theorem mix_bounds {s R : ℝ} {V W : Density} (hv : mass V = s) (hw : mass W = s)
    (lv : variation V ≤ R) (lw : variation W ≤ R) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    mass (mix V W t) = s ∧ variation (mix V W t) ≤ R := by
  constructor
  · rw [mix,mass_lin,hv,hw]
    ring
  · have h := variation_lin V W (1-t) t
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left lv (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left lw ht.1])

theorem mix_signed {V W : Density} {x y : Point}
    (h₁ : 0 < V x) (h₂ : 0 < W x) (h₃ : V y < 0) (h₄ : W y < 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : changes (mix V W t) := by
  refine ⟨⟨x,?_⟩,y,?_⟩
  · change 0 < (1-t)*V x + t*W x
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h₁.le) (mul_pos h h₂)
  · change (1-t)*V y + t*W y < 0
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using h₃
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₃.le)
        (mul_neg_of_pos_of_neg h h₄)

theorem crossing {a : ℝ} (ha : 0 < a) (V W : Density)
    (hv : level (kernel a) volume V < 1) (hw : 1 < level (kernel a) volume W) :
    ∃ t ∈ Icc (0:ℝ) 1, first a (mix V W t) := by
  have hc := continuous_kernel ha
  let f := fun t => level (kernel a) volume (mix V W t)
  have h : Continuous f := (level_continuous _ _ hc).comp
    (show Continuous (mix V W) by unfold mix; fun_prop)
  have h₀ : f 0 < 1 := by simpa [f,mix] using hv
  have h₁ : 1 < f 1 := by simpa [f,mix] using hw
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show (1:ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁.le⟩)
  exact ⟨t,ht,(principal_iff _ _ hc _).mpr he⟩

end Spectral.Circle
