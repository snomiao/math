import Spectral.Notch

/-! A three-site signed form. The trial direction is tilted by q at
each barrier. Its relative loss is at most 2q². -/
noncomputable section
open Set Real MeasureTheory Module
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def cellScore (q h A B C : ℝ) := (1-q)/h * (2*q*B^2 - A^2 - C^2)

theorem cell_upper {q h : ℝ} (hq : q ≤ 1) (hh : 0 < h) (A B C : ℝ) :
    cellScore q h A B C * (2*h) ≤ q*(2*B-A-C)^2 := by
  have he : q*(2*B-A-C)^2 - cellScore q h A B C*(2*h) =
      (2*q*B-A-C)^2 + (1-q)*(A-C)^2 := by
    unfold cellScore
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg
    (sub_nonneg.mpr hq) (sq_nonneg _)))

theorem cell_lower {q h : ℝ} (hq : 0 ≤ q) (hh : 0 < h) (t : ℝ) :
    q*(1-2*q^2)*(t*(t*(2*h*((1-q)^2+q^2)))) ≤
      cellScore q h (t*(q*h)) (t*h) (t*(q*h)) := by
  apply sub_nonneg.mp
  have he : cellScore q h (t*(q*h)) (t*h) (t*(q*h)) -
      q*(1-2*q^2)*(t*(t*(2*h*((1-q)^2+q^2)))) = 2*q^3*h*t^2*(1-2*q)^2 := by
    unfold cellScore
    field_simp
    ring
  rw [he]
  positivity

namespace Four
variable {a : ℝ} {l r : Point} (g : Four a l r)

def tilted (q : ℝ) := (1-2*q) • g.peak + q • g.tent

def atomic (q : ℝ) (u : Space) :=
  cellScore q g.h (coordinate a u g.x) (coordinate a u g.y) (coordinate a u g.z)

theorem peak_local (ha : 0 < a) : LocalVector a l r g.peak := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    have h := g.peak_y ha
    simp [hz,coordinate] at h
    exact g.pos.ne h
  · intro x hx
    exact g.peak_off ha x (hx.imp (fun h => h.trans g.lx.le) (fun h => g.zr.le.trans h))
  · intro u hu
    rw [peak,notch_dual ha g.small_mid,hu _ g.ly.le g.yr.le,
      hu _ g.lx.le (g.xy.trans g.yr).le,hu _ (g.ly.trans g.yz).le g.zr.le]
    ring

theorem peak_square (ha : 0 < a) : ⟪g.peak,g.peak⟫_ℝ = 2*g.h := by
  have e : ⟪g.peak,g.peak⟫_ℝ = _ := notch_dual ha g.small_mid g.peak
  rw [e,g.peak_y ha,g.peak_off ha g.x (.inl le_rfl),g.peak_off ha g.z (.inr le_rfl)]
  ring

theorem tilted_at (ha : 0 < a) (q : ℝ) :
    coordinate a (g.tilted q) g.x = q*g.h ∧
    coordinate a (g.tilted q) g.y = g.h ∧
    coordinate a (g.tilted q) g.z = q*g.h := by
  simp only [tilted,coord_add,coord_smul,g.peak_off ha g.x (.inl le_rfl),
    g.peak_off ha g.z (.inr le_rfl),g.peak_y ha,g.tent_y ha,g.tent_x ha,g.tent_z ha]
  constructor
  · ring
  constructor <;> ring

theorem tilted_local (ha : 0 < a) (q : ℝ) : LocalVector a l r (g.tilted q) := by
  refine ⟨?_,?_,?_⟩
  · intro hz
    have h := (g.tilted_at ha q).2.1
    simp [hz,coordinate] at h
    exact g.pos.ne h
  · intro x hx
    rw [tilted,coord_add,coord_smul,coord_smul,(g.peak_local ha).vanishes x hx,
      g.tent_off ha x hx]
    ring
  · intro u hu
    rw [tilted,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      (g.peak_local ha).dual u hu,tent,notch_dual ha g.large_mid,hu _ g.ly.le g.yr.le,
      hu _ le_rfl (g.ly.trans g.yr).le,hu _ (g.ly.trans g.yr).le le_rfl]
    ring

theorem tilted_square (ha : 0 < a) (q : ℝ) :
    ⟪g.tilted q,g.tilted q⟫_ℝ = 2*g.h*((1-q)^2+q^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := g.tilted_at ha q
  have hv := (g.tilted_local ha q).vanishes
  conv_lhs => rhs; unfold tilted
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,peak,tent,
    notch_dual ha g.small_mid,notch_dual ha g.large_mid,h₁,h₂,h₃,
    hv l (.inl le_rfl),hv r (.inr le_rfl)]
  ring

theorem cell (ha : 0 < a) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    Cell a l r q (q*(1-2*q^2)) (g.atomic q) := by
  constructor
  · refine ⟨g.tilted q,g.tilted_local ha q,fun t => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := g.tilted_at ha q
    rw [real_inner_smul_right,real_inner_smul_left,g.tilted_square ha,atomic,
      coord_smul,coord_smul,coord_smul,h₁,h₂,h₃]
    exact cell_lower hq g.pos t
  · refine ⟨g.peak,g.peak_local ha,fun u => ?_⟩
    rw [g.peak_square ha,peak,notch_dual ha g.small_mid]
    exact cell_upper hu g.pos _ _ _
  · intro u v hv
    simp only [atomic,coord_add,hv _ g.lx.le (g.xy.trans g.yr).le,hv _ g.ly.le g.yr.le,
      hv _ (g.ly.trans g.yz).le g.zr.le,add_zero]

end Four
end Spectral.Dirichlet
