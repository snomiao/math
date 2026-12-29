import Spectral.Cluster

/-! Corrections with prescribed integral. A negative bump lies in the
right half. Both correcting bumps make an arbitrarily small contribution
to the Rayleigh form because both endpoint evaluations vanish. -/
noncomputable section
open Set MeasureTheory Module Submodule Metric
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

theorem quiet_bumps {a η : ℝ} (ha : 0 < a) (he : 0 < η) :
    ∃ (x y : Point) (P N : Density), x.val < 1/4 ∧ 3/4 < y.val ∧
      Spike x (1/4) 1 P ∧ Spike y (1/4) 1 N ∧
      (∀ u, |form a P u| ≤ η*⟪u,u⟫_ℝ) ∧ (∀ u, |form a N u| ≤ η*⟪u,u⟫_ℝ) := by
  have hc := continuous_vector ha
  let F := fun x => ‖vector a x‖ * ‖vector a x‖
  have hf : Continuous F := hc.norm.mul hc.norm
  obtain ⟨d,hd,hl⟩ := Metric.continuous_iff.mp hf left η he
  obtain ⟨r,hr,hu⟩ := Metric.continuous_iff.mp hf right η he
  let t := min (min d r) (1/4) / 2
  have hi : 0 < min (min d r) (1/4) := lt_min (lt_min hd hr) (by norm_num)
  have ht : 0 < t := half_pos hi
  have hs : t < min (min d r) (1/4) := half_lt_self hi
  have hq : t < 1/4 := hs.trans_le (min_le_right _ _)
  let x : Point := ⟨t,ht.le,by linarith⟩
  let y : Point := ⟨1-t,by linarith,by linarith⟩
  have hx : dist x left < d := by
    change dist t (0:ℝ) < d
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy : dist y right < r := by
    change dist (1-t) (1:ℝ) < r
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht]
    exact hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have small (z : Point) (hp : 0 < z.val) (hq' : z.val < 1) (hz : F z < η) :
      ∃ W, Spike z (1/4) 1 W ∧ ∀ u, |form a W u| ≤ η*⟪u,u⟫_ℝ := by
    obtain ⟨W,hw,hb⟩ := packet hc hp hq' (by norm_num : (0:ℝ) < 1/4) 0
      (b := 1) (ε := η) (by simpa [F] using hz)
    exact ⟨W,hw,fun u => by simpa [form] using hb u⟩
  obtain ⟨P,hP,hp⟩ := small x ht (show t < 1 by linarith)
    (by simpa [F,left_value ha,Real.dist_eq] using hl x hx)
  obtain ⟨N,hN,hn⟩ := small y (show 0 < 1-t by linarith) (show 1-t < 1 by linarith)
    (by simpa [F,right_value ha,Real.dist_eq] using hu y hy)
  exact ⟨x,y,P,N,hq,show 3/4 < 1-t by linarith,hP,hN,hp,hn⟩

/-- A common separation of the signs ensures that variation is affine
on the trial path. -/
def separated (W : Density) : Prop :=
  (∀ z : Point, z.val ≤ 1/2 → 0 ≤ W z) ∧ ∀ z : Point, 1/2 ≤ z.val → W z ≤ 0

structure Trial (a s ε c δ : ℝ) (k : ℕ) (W : Density) (E : Submodule ℝ Space) : Prop where
  finite : FiniteDimensional ℝ E
  dim : finrank ℝ E = k
  regular : smoothCore W
  integral : mass W = s
  negative : mass (positive (-W)) = (|s|+ε-s)/2
  split : separated W
  approx : Near (form a W) E c (c*δ)

theorem mass_ge {V : Density} (hv : ∀ x, 0 ≤ V x) : 0 ≤ mass V := integral_nonneg hv

theorem balance {a ε c δ : ℝ} {k : ℕ} {V : Density} {E : Submodule ℝ Space}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < δ) (s : ℝ)
    (h : Cluster a k (δ/2) V E) (hsmall : 2*c*(mass V+1) ≤ ε) :
    ∃ W, Trial a s ε c δ k W E := by
  let b := (|s|+ε+s)/2 - c*mass V
  let d := (|s|+ε-s)/2
  have hm := mass_ge h.pos
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) hsmall
  have hd' : 0 < d := by unfold d; linarith [le_abs_self s]
  have hb : 0 < b := by unfold b; linarith [neg_le_abs s]
  let η := (c*δ/2)/(b+d)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨x,y,P,N,hx,hy,hP,hN,hp,hn⟩ := quiet_bumps ha he
  let W := c • V + (1:ℝ) • (b • P + (-d) • N)
  have right_eq (z : Point) (hz : 1/2 ≤ z.val) : W z = -(d*N z) := by
    have hzx : 1/4 ≤ dist z x := by
      rw [Subtype.dist_eq,Real.dist_eq]
      exact le_trans (by linarith : (1:ℝ)/4 ≤ z.val-x.val) (le_abs_self _)
    change c * V z + 1*(b*P z + (-d)*N z) = _
    rw [h.zero z hz,hP.zero z hzx]
    ring
  have away (z : Point) (hz : z.val ≤ 1/2) : N z = 0 := by
    apply hN.zero
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm]
    exact le_trans (by linarith : (1:ℝ)/4 ≤ y.val-z.val) (le_abs_self _)
  have signs : separated W := by
    constructor
    · intro z hz
      change 0 ≤ c*V z + 1*(b*P z + (-d)*N z)
      rw [away z hz,mul_zero,add_zero,one_mul]
      exact add_nonneg (mul_nonneg hc.le (h.pos z)) (mul_nonneg hb.le (hP.nonneg z))
    · intro z hz
      rw [right_eq z hz]
      exact neg_nonpos.mpr (mul_nonneg hd'.le (hN.nonneg z))
  refine ⟨W,h.finite,h.dim,(h.regular.smul _).add
    (((hP.regular.smul _).add (hN.regular.smul _)).smul _),?_,?_,signs,?_⟩
  · unfold W b d
    rw [mass_lin,mass_lin,hP.unit,hN.unit]
    ring
  · have eq : positive (-W) = d • N := by
      ext z
      change max (-W z) 0 = d*N z
      rcases le_total z.val (1/2) with hz|hz
      · rw [max_eq_right (neg_nonpos.mpr (signs.1 z hz)),away z hz,mul_zero]
      · rw [max_eq_left (neg_nonneg.mpr (signs.2 z hz)),right_eq z hz,neg_neg]
    rw [eq]
    change (∫ z, d*N z) = d
    rw [integral_const_mul]
    change d * mass N = d
    rw [hN.unit,mul_one]
  · have hq : Near (form a W) E c (c*(δ/2)+c*δ/2) := by
      apply h.approx.perturb hc.le
      intro u
      unfold form W
      rw [test_affine (continuous_vector ha),test_affine (continuous_vector ha),
        one_mul,add_sub_cancel_left]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos hb,abs_of_pos hd']
      have eq : (b+d)*η = c*δ/2 := mul_div_cancel₀ _ (add_pos hb hd').ne'
      refine (add_le_add (mul_le_mul_of_nonneg_left (hp u) hb.le)
        (mul_le_mul_of_nonneg_left (hn u) hd'.le)).trans ?_
      rw [← add_mul,← mul_assoc,eq]
    rwa [show c*(δ/2)+c*δ/2 = c*δ by ring] at hq

end Spectral.Dirichlet
