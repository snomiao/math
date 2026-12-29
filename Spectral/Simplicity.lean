import Spectral.DirichletSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniqueness at zero Cauchy data and simplicity of the positive
Dirichlet spectrum. The coefficient can change sign. -/
noncomputable section
open Set Real MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

theorem energy_sign {x y b c : ℝ} (hc : |1+b| ≤ c) :
    2*x*y + 2*y*(b*x) - c*(x^2+y^2) ≤ 0 := by
  have hb : |2*x*y| ≤ x^2+y^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  have h := (le_abs_self (2*x*y*(1+b))).trans
    (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) (by positivity) :
      |2*x*y*(1+b)| ≤ (x^2+y^2)*c)
  linarith only [h]

theorem zero_data {a t : ℝ} {W : Density} {u v : ℝ → ℝ}
    (h : system a W t u v) (hu : u 0 = 0) (hv : v 0 = 0) (x : Point) : u x = 0 := by
  let B := fun y : Point => |1+(a^2-t*W y)|
  have hB : Continuous B := by unfold B; fun_prop
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hB.continuousOn
  let c := B z
  let F := fun s => exp (-c*s)*(u s^2+v s^2)
  have hd (s : Point) : DifferentiableAt ℝ F s ∧ deriv F s ≤ 0 := by
    obtain ⟨h₁,h₂⟩ := h s
    have he := (((hasDerivAt_id' s.val).const_mul (-c)).exp).mul
      ((h₁.pow 2).add (h₂.pow 2))
    have eq : HasDerivAt F (exp (-c*s) *
        (2*u s*v s+2*v s*((a^2-t*W s)*u s) - c*(u s^2+v s^2))) s := by
      convert he using 1
      simp only [Pi.add_apply,Pi.pow_apply]
      ring
    refine ⟨eq.differentiableAt,?_⟩
    rw [eq.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (energy_sign (hm (mem_univ s)))
  have ha : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y hy => (hd ⟨y,hy⟩).1.continuousAt.continuousWithinAt
    · exact fun y hy => (hd ⟨y,interior_subset hy⟩).1.differentiableWithinAt
    · exact fun y hy => (hd ⟨y,interior_subset hy⟩).2
  have hle := ha (left_mem_Icc.mpr zero_le_one) x.property x.property.1
  have hz : F 0 = 0 := by simp [F,hu,hv]
  rw [hz] at hle
  have hb : u x^2+v x^2 ≤ 0 := nonpos_of_mul_nonpos_right hle (exp_pos _)
  nlinarith [sq_nonneg (v x)]

theorem system.subtract {a t : ℝ} {W : Density} {u v U V : ℝ → ℝ}
    (h : system a W t u v) (H : system a W t U V) (c : ℝ) :
    system a W t (fun x => u x - c*U x) (fun x => v x - c*V x) := by
  intro x
  refine ⟨(h x).1.sub ((H x).1.const_mul c),?_⟩
  convert (h x).2.sub ((H x).2.const_mul c) using 1
  ring

theorem simple {a t : ℝ} {W : Density} (ha : 0 < a) (u v : Space)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : ∀ z, ⟪u,z⟫_ℝ = t*mixed (vector a) volume W u z)
    (h₂ : ∀ z, ⟪v,z⟫_ℝ = t*mixed (vector a) volume W v z) :
    ⟪u,v⟫_ℝ ≠ 0 := by
  obtain ⟨U,D,hU,_,eu,hu'⟩ := weak_state ha h₁
  obtain ⟨V,G,hV,_,ev,hv'⟩ := weak_state ha h₂
  have hn : G 0 ≠ 0 := by
    intro hg
    have hz (x : Point) : ⟪v,vector a x⟫_ℝ = 0 := (hv' x).symm.trans (zero_data ev hV hg x)
    have hi := h₂ v
    simp [mixed,hz] at hi
    exact hv hi
  let c := D 0 / G 0
  have hd := zero_data (eu.subtract ev c) (by simp [hU,hV])
    (by dsimp [c]; rw [div_mul_cancel₀ _ hn,sub_self])
  have eq (x : Point) : ⟪u,vector a x⟫_ℝ = c*⟪v,vector a x⟫_ℝ := by
    rw [← hu',← hv']
    exact sub_eq_zero.mp (hd x)
  have hmix : mixed (vector a) volume W u u = c*mixed (vector a) volume W v u := by
    rw [mixed,mixed,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [eq]
    ring
  intro hz
  have he := h₁ u
  rw [hmix,mul_left_comm,← h₂ u,real_inner_comm u v] at he
  rw [hz,mul_zero] at he
  exact (real_inner_self_pos.mpr hu).ne' he

end Spectral.Dirichlet
