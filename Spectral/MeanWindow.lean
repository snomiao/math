import Spectral.ForwardGrid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic

/-! Varying the positive mean. Work at unit mean and radius r/s.
The same lemmas apply to an observable or its negative. Strict
comparison is used only at a smaller-radius optimizer. -/
noncomputable section
open Set
namespace Spectral.MeanWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ball (m : E →ₗ[ℝ] ℝ) (u : ℝ) : Set E :=
  {x | m x = 1 ∧ ‖x‖ ≤ u}

/-- Radial interpolation at fixed unit mean. -/
theorem radial {m : E →ₗ[ℝ] ℝ} {u v : ℝ} {z x : E}
    (hz : m z = 1) (hn : ‖z‖ = 1)
    (hv : 1 < v) (hu : v ≤ u) (hx : x ∈ ball m u) :
    ∃ y ∈ ball m v, ‖x-y‖ ≤ (u+1)/(u-1)*(u-v) := by
  let t := (v-1)/(u-1)
  have d := sub_pos.mpr (hv.trans_le hu)
  have pos := sub_pos.mpr hv
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one d).mpr (sub_le_sub_right hu _)
  have h := sub_nonneg.mpr ht'
  have e : t*(u-1) = v-1 := div_mul_cancel₀ _ d.ne'
  obtain ⟨hm,hx⟩ := hx
  refine ⟨(1-t) • z + t • x,⟨?_,?_⟩,?_⟩
  · simp [map_add,map_smul,hz,hm]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg h,abs_of_nonneg ht,hn]
    linarith only [e,mul_le_mul_of_nonneg_left hx ht]
  · rw [show x-((1-t) • z+t • x)=(1-t) • (x-z) by
          simp only [smul_sub,sub_smul,one_smul]; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    have l := (norm_sub_le x z).trans (add_le_add hx hn.le)
    refine (mul_le_mul_of_nonneg_left l h).trans ?_
    apply le_of_eq
    unfold t
    field_simp
    ring

theorem modulus {m : E →ₗ[ℝ] ℝ} {u v M : ℝ} {z x y : E} {f : E → ℝ}
    (hz : m z = 1) (hn : ‖z‖ = 1) (hM : 0 ≤ M)
    (hv : 1 < v) (hu : v ≤ u)
    (hx : x ∈ ball m u) (hy : y ∈ ball m v)
    (mx : ∀ w ∈ ball m u, f w ≤ f x) (my : ∀ w ∈ ball m v, f w ≤ f y)
    (lip : ∀ w ∈ ball m u, |f x-f w| ≤ M*‖x-w‖) :
    0 ≤ f x-f y ∧ f x-f y ≤ M*((u+1)/(u-1)*(u-v)) := by
  have sub : ball m v ⊆ ball m u := fun _ hw => ⟨hw.1,hw.2.trans hu⟩
  obtain ⟨w,hw,close⟩ := radial hz hn hv hu hx
  refine ⟨sub_nonneg.mpr (mx y (sub hy)),?_⟩
  have up := (lip w (sub hw)).trans (mul_le_mul_of_nonneg_left close hM)
  exact (sub_le_sub_left (my w hw) _).trans ((le_abs_self _).trans up)

theorem strict_order {m : E →ₗ[ℝ] ℝ} {r s t : ℝ} {x y : E} {f : E → ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : s < t)
    (hy : y ∈ ball m (r/t)) (mx : ∀ w ∈ ball m (r/s), f w ≤ f x)
    (perturb : ∀ ε : ℝ, 0 < ε → ∃ h : E, m h = 0 ∧ ‖h‖ < ε ∧ f y < f (y+h)) :
    f y < f x := by
  have pos : 0 < r/s-r/t := sub_pos.mpr (div_lt_div_of_pos_left hr hs ht)
  obtain ⟨h,hm,hn,up⟩ := perturb _ pos
  refine up.trans_le (mx _ ⟨?_,?_⟩)
  · rw [map_add,hy.1,hm,add_zero]
  · exact (norm_add_le _ _).trans (by linarith only [hn,hy.2])

theorem equality_floor {m : E →ₗ[ℝ] ℝ} {u c : ℝ} {x : E} {f : E → ℝ}
    (bound : ∀ w ∈ ball m u, c ≤ f w)
    (minimizes : ∀ w ∈ ball m u, f x ≤ f w)
    (hx : x ∈ ball m u) (pair : ∃ w ∈ ball m u, f w = c) : f x = c := by
  obtain ⟨w,hw,e⟩ := pair
  exact le_antisymm ((minimizes w hw).trans e.le) (bound x hx)

theorem gap_order {s t g h : ℝ} (hs : 0 < s) (ht : s < t)
    (pos : 0 < h) (ord : t*h < s*g) : h < g :=
  lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right ht pos).trans ord) hs.le

/-- Open intervals with continuous endpoints fill their entire
interior range over an interval of means. -/
theorem fill {d e u v z : ℝ} {lo hi : ℝ → ℝ}
    (hu : u ∈ Icc d e) (hv : v ∈ Icc d e)
    (hl : ContinuousOn lo (Icc d e)) (hh : ContinuousOn hi (Icc d e))
    (sep : ∀ x ∈ Icc d e, lo x < hi x)
    (left : lo u < z) (right : z < hi v) :
    ∃ x ∈ Icc d e, lo x < z ∧ z < hi x := by
  rcases lt_or_ge z (hi u) with a|a
  · exact ⟨u,hu,left,a⟩
  rcases lt_or_ge (lo v) z with b|b
  · exact ⟨v,hv,b,right⟩
  have target : 2*z ∈ Icc ((lo+hi) u) ((lo+hi) v) := by
    simp only [mem_Icc,Pi.add_apply]
    constructor <;> linarith only [a,b,left,right]
  obtain ⟨x,hx,eq⟩ := isPreconnected_Icc.intermediate_value hu hv (hl.add hh) target
  change lo x+hi x = 2*z at eq
  exact ⟨x,hx,by linarith only [eq,sep x hx],by linarith only [eq,sep x hx]⟩

end Spectral.MeanWindow
