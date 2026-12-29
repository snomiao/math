import Spectral.Classical
import Spectral.Gluing

/-! The first positive classical Camassa–Holm eigenvalue in the original
sign convention. Both the prescribed eigenvalue and mean are unscaled. -/
noncomputable section
open Set MeasureTheory
namespace Spectral.Circle

/-- y'' = y/4 + t m y, with both endpoint conditions periodic. -/
def cmSpectrum (m : Density) := classical (1/2) (-m)

def cmCosts (C : Density → Prop) (Λ h : ℝ) : Set ℝ :=
  {r | ∃ m : Density, C m ∧ changes m ∧ mass m = h ∧
    IsLeast (cmSpectrum m) Λ ∧ variation m = r}

def cmValue (Λ h : ℝ) := phase (1/2) (-Λ*h) / Λ

theorem cm_formula (Λ h : ℝ) :
    cmValue Λ h =
      (if -Λ*h < Real.tanh (1/4) then
         Real.sqrt ((-Λ*h)^2 + 4*(1-(-Λ*h)/Real.tanh (1/4))) else -Λ*h) / Λ := by
  have hg : green (1/2) 0 = 1 / Real.tanh (1/4) := by
    rw [green,Real.tanh_eq_sinh_div_cosh,sub_zero,
      show (1:ℝ)/2 * (1/2) = 1/4 by norm_num,show (1:ℝ)/2/2 = 1/4 by norm_num,
      show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    simp only [one_div,inv_div]
  have ht : 0 < Real.tanh (1/4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  simp only [cmValue,phase,hg,one_div_mul_eq_div,div_lt_iff₀ ht,one_mul,radius,
    show 1/(4*((1:ℝ)/2)^2) = 1 by norm_num,div_one]

theorem cm_scale {Λ : ℝ} (hΛ : 0 < Λ) (m : Density) (t : ℝ) :
    t ∈ classical (1/2) ((-Λ) • m) ↔ t*Λ ∈ cmSpectrum m := by
  have eq (x : Point) (u : ℝ → ℝ) :
      t*(((-Λ) • m) x*u x) = t*Λ*((-m) x*u x) := by
    change t*((-Λ*m x)*u x) = t*Λ*((-m x)*u x)
    ring
  simp only [cmSpectrum,classical,mem_setOf,eq,mul_pos_iff_of_pos_right hΛ]

theorem cm_first {Λ : ℝ} (hΛ : 0 < Λ) (m : Density) :
    IsLeast (cmSpectrum m) Λ ↔ first (1/2) ((-Λ) • m) := by
  unfold first
  rw [← spectrum_eq (by norm_num : (0:ℝ) < 1/2)]
  constructor
  · intro h
    constructor
    · exact (cm_scale hΛ m 1).mpr (by simpa using h.1)
    · intro t ht
      have hm := h.2 ((cm_scale hΛ m t).mp ht)
      exact le_of_mul_le_mul_right (by simpa using hm : 1*Λ ≤ t*Λ) hΛ
  · intro h
    constructor
    · simpa using (cm_scale hΛ m 1).mp h.1
    · intro t ht
      have hm := h.2 ((cm_scale hΛ m (t/Λ)).mpr (by rwa [div_mul_cancel₀ t hΛ.ne']))
      simpa using (le_div_iff₀ hΛ).mp hm

theorem mass_mul (m : Density) (k : ℝ) : mass (k • m) = k*mass m := by
  change (∫ x, k*m x) = _
  rw [integral_const_mul]
  rfl

theorem variation_mul (m : Density) (k : ℝ) : variation (k • m) = |k| * variation m := by
  change (∫ x, |k*m x|) = _
  simp_rw [abs_mul,integral_const_mul]
  rfl

theorem changes_neg {m : Density} (h : changes m) {k : ℝ} (hk : k < 0) : changes (k • m) := by
  obtain ⟨⟨x,hx⟩,y,hy⟩ := h
  exact ⟨⟨y,mul_pos_of_neg_of_neg hk hy⟩,x,mul_neg_of_neg_of_pos hk hx⟩

theorem cm_lower {C : Density → Prop} {Λ h r : ℝ} (hΛ : 0 < Λ)
    (hr : r ∈ cmCosts C Λ h) : -Λ*h < 1/4 ∧ cmValue Λ h < r := by
  obtain ⟨m,_,hw,hm,he,rfl⟩ := hr
  have hp := (cm_first hΛ m).mp he
  have hc := changes_neg hw (neg_neg_of_pos hΛ)
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hl := strict_cost ha _ hc hp
  have hcap := cap ha _ hc.2 hp
  rw [mass_mul,hm,variation_mul,abs_neg,abs_of_pos hΛ] at hl
  rw [mass_mul,hm] at hcap
  refine ⟨by linarith,?_⟩
  rw [cmValue,div_lt_iff₀ hΛ,mul_comm (variation m)]
  exact hl

theorem cm_diagram (C : Density → Prop) (hC : ∀ m, smoothCore m → C m)
    {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ) :
    (-Λ*h < 1/4 → IsGLB (cmCosts C Λ h) (cmValue Λ h) ∧
      cmValue Λ h ∉ cmCosts C Λ h) ∧
    (1/4 ≤ -Λ*h → cmCosts C Λ h = ∅) := by
  constructor
  · intro hs
    refine ⟨⟨fun _ hr => (cm_lower hΛ hr).2.le,?_⟩,fun h => (cm_lower hΛ h).2.false⟩
    intro z hz
    by_contra! hlt
    obtain ⟨R,hr,hr'⟩ := exists_between ((div_lt_iff₀ hΛ).mp hlt)
    have ha : (0:ℝ) < 1/2 := by norm_num
    obtain ⟨W,hW,hw,hm,he,hv⟩ := recover_smooth ha
      (show -Λ*h < ((1:ℝ)/2)^2 by linarith) hr
    let m := (-Λ)⁻¹ • W
    have mi : mass m = h := by
      rw [show m = (-Λ)⁻¹ • W from rfl,mass_mul,hm,inv_mul_cancel_left₀ (by linarith)]
    have fi : IsLeast (cmSpectrum m) Λ := by
      rw [cm_first hΛ]
      unfold m
      rw [smul_inv_smul₀ (by linarith : -Λ ≠ 0)]
      exact he
    have hb : variation m ∈ cmCosts C Λ h :=
      ⟨m,hC m (hW.smul _),changes_neg hw (inv_lt_zero.mpr (neg_neg_of_pos hΛ)),mi,fi,rfl⟩
    have hx := hz hb
    apply (not_lt_of_ge hx)
    unfold m
    rw [variation_mul,abs_inv,abs_neg,abs_of_pos hΛ,inv_mul_eq_div,div_lt_iff₀ hΛ]
    exact hv.trans_lt hr'
  · intro hs
    exact Set.eq_empty_of_forall_notMem fun _ hr => (cm_lower hΛ hr).1.not_ge hs

theorem cm_smooth {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ) :
    (-Λ*h < 1/4 → IsGLB (cmCosts smoothPeriodic Λ h) (cmValue Λ h) ∧
      cmValue Λ h ∉ cmCosts smoothPeriodic Λ h) ∧
    (1/4 ≤ -Λ*h → cmCosts smoothPeriodic Λ h = ∅) :=
  cm_diagram _ core_smooth hΛ h

theorem cm_continuous {Λ : ℝ} (hΛ : 0 < Λ) (h : ℝ) :
    (-Λ*h < 1/4 → IsGLB (cmCosts continuousPeriodic Λ h) (cmValue Λ h) ∧
      cmValue Λ h ∉ cmCosts continuousPeriodic Λ h) ∧
    (1/4 ≤ -Λ*h → cmCosts continuousPeriodic Λ h = ∅) :=
  cm_diagram _ core_continuous hΛ h

end Spectral.Circle
