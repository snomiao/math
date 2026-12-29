import Spectral.Windows

/-! Hat functions in the integrating-factor coordinate J. Four equal
J-lengths suffice for a cell with one attractive site and two barriers. -/
noncomputable section
open Set Real MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

theorem mid_exists {a : ℝ} (ha : 0 < a) {l r : Point} (hlr : l < r) :
    ∃ x : Point, l < x ∧ x < r ∧ 2*size a x = size a l + size a r := by
  have hc : Continuous (size a) := by unfold size; fun_prop
  have hl : size a l < size a r := size_mono ha hlr
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show l.val ≤ r.val from hlr.le)
    hc.continuousOn (show (size a l+size a r)/2 ∈ Icc (size a l) (size a r) from
      ⟨by linarith, by linarith⟩)
  let x : Point := ⟨y,l.property.1.trans hy.1,hy.2.trans r.property.2⟩
  refine ⟨x,(size_mono ha).lt_iff_lt.mp ?_,(size_mono ha).lt_iff_lt.mp ?_,?_⟩
  · change size a l < size a y
    linarith
  · change size a y < size a r
    linarith
  · change 2*size a y = _
    linarith

structure Four (a : ℝ) (l r : Point) where
  x : Point
  y : Point
  z : Point
  h : ℝ
  lx : l < x
  xy : x < y
  yz : y < z
  zr : z < r
  pos : 0 < h
  dx : size a x = size a l + h
  dy : size a y = size a l + 2*h
  dz : size a z = size a l + 3*h
  dr : size a r = size a l + 4*h

theorem four_exists {a : ℝ} (ha : 0 < a) {l r : Point} (hlr : l < r) :
    Nonempty (Four a l r) := by
  obtain ⟨y,ly,yr,hy⟩ := mid_exists ha hlr
  obtain ⟨x,lx,xy,hx⟩ := mid_exists ha ly
  obtain ⟨z,yz,zr,hz⟩ := mid_exists ha yr
  exact ⟨⟨x,y,z,size a x - size a l,lx,xy,yz,zr,sub_pos.mpr (size_mono ha lx),
    by ring,by linarith,by linarith,by linarith⟩⟩

def notch (a : ℝ) (l t r : Point) :=
  (2:ℝ) • primitive a t - primitive a l - primitive a r

theorem prim_le {a : ℝ} (ha : 0 < a) {x y : Point} (h : x ≤ y) :
    ⟪primitive a x,primitive a y⟫_ℝ = size a x :=
  primitive_inner ha x.property.1 h

theorem prim_ge {a : ℝ} (ha : 0 < a) {x y : Point} (h : y ≤ x) :
    ⟪primitive a x,primitive a y⟫_ℝ = size a y := by
  rw [real_inner_comm,prim_le ha h]

variable {a : ℝ} {l t r : Point}

theorem notch_dual (ha : 0 < a) (he : 2*size a t = size a l + size a r) (u : Space) :
    ⟪u,notch a l t r⟫_ℝ =
      2*coordinate a u t - coordinate a u l - coordinate a u r := by
  simp only [notch,inner_sub_right,real_inner_smul_right,coord_eq ha,div_eq_mul_inv]
  linear_combination (size a 1)⁻¹ * ⟪u,primitive a 1⟫_ℝ * he

theorem notch_formula (ha : 0 < a) (he : 2*size a t = size a l + size a r) (x : Point) :
    coordinate a (notch a l t r) x = 2*⟪primitive a t,primitive a x⟫_ℝ -
      ⟪primitive a l,primitive a x⟫_ℝ - ⟪primitive a r,primitive a x⟫_ℝ := by
  have h : ⟪notch a l t r,primitive a 1⟫_ℝ = 0 := by
    rw [notch,inner_sub_left,inner_sub_left,real_inner_smul_left]
    change 2*⟪primitive a t,primitive a right⟫_ℝ - ⟪primitive a l,primitive a right⟫_ℝ -
      ⟪primitive a r,primitive a right⟫_ℝ = _
    rw [prim_le ha (show t ≤ right from t.property.2),prim_le ha (show l ≤ right from l.property.2),
      prim_le ha (show r ≤ right from r.property.2)]
    linarith only [he]
  rw [coord_eq ha,h,mul_zero,sub_zero,notch,inner_sub_left,inner_sub_left,real_inner_smul_left]

theorem notch_off (ha : 0 < a) (hl : l ≤ t) (hr : t ≤ r)
    (he : 2*size a t = size a l + size a r) : off a l r (notch a l t r) := by
  intro x hx
  rw [notch_formula ha he]
  rcases hx with hx|hx
  · rw [prim_ge ha (hx.trans hl),prim_ge ha hx,prim_ge ha (hx.trans (hl.trans hr))]
    ring
  · rw [prim_le ha (hr.trans hx),prim_le ha ((hl.trans hr).trans hx),prim_le ha hx]
    linarith only [he]

theorem notch_peak (ha : 0 < a) (hl : l ≤ t) (hr : t ≤ r)
    (he : 2*size a t = size a l + size a r) :
    coordinate a (notch a l t r) t = size a t - size a l := by
  rw [notch_formula ha he,prim_le ha (show t ≤ t from le_rfl),prim_le ha hl,prim_ge ha hr]
  ring

namespace Four
variable (g : Four a l r)

def peak := notch a g.x g.y g.z
def tent := notch a l g.y r

theorem small_mid : 2*size a g.y = size a g.x + size a g.z := by rw [g.dx,g.dy,g.dz]; ring
theorem large_mid : 2*size a g.y = size a l + size a r := by rw [g.dy,g.dr]; ring
theorem ly : l < g.y := g.lx.trans g.xy
theorem yr : g.y < r := g.yz.trans g.zr

theorem peak_off (ha : 0 < a) : off a g.x g.z g.peak :=
  notch_off ha g.xy.le g.yz.le g.small_mid

theorem tent_off (ha : 0 < a) : off a l r g.tent :=
  notch_off ha g.ly.le g.yr.le g.large_mid

theorem peak_y (ha : 0 < a) : coordinate a g.peak g.y = g.h := by
  rw [peak,notch_peak ha g.xy.le g.yz.le g.small_mid,g.dy,g.dx]
  ring

theorem tent_y (ha : 0 < a) : coordinate a g.tent g.y = 2*g.h := by
  rw [tent,notch_peak ha g.ly.le g.yr.le g.large_mid,g.dy]
  ring

theorem tent_x (ha : 0 < a) : coordinate a g.tent g.x = g.h := by
  rw [tent,notch_formula ha g.large_mid,prim_ge ha g.xy.le,prim_le ha g.lx.le,
    prim_ge ha (g.xy.trans g.yr).le,g.dx]
  ring

theorem tent_z (ha : 0 < a) : coordinate a g.tent g.z = g.h := by
  rw [tent,notch_formula ha g.large_mid,prim_le ha g.yz.le,prim_le ha (g.ly.trans g.yz).le,
    prim_ge ha g.zr.le,g.dy,g.dz]
  ring

end Four
end Spectral.Dirichlet
