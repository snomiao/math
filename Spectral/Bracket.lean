import Spectral.Balance
import Spectral.Path

/-! Two trials with one scale bracket a prescribed ratio. Along their
affine path the earlier reciprocal stays positive. -/
noncomputable section
open Set MeasureTheory Module Submodule
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

theorem two_trials {a ε δ : ℝ} (ha : 0 < a) (he : 0 < ε) (hd : 0 < δ)
    (s : ℝ) (k l : ℕ) :
    ∃ (c : ℝ) (V W : Density) (E F : Submodule ℝ Space), 0 < c ∧
      Trial a s ε c δ k V E ∧ Trial a s ε c δ l W F := by
  obtain ⟨A,E,hA⟩ := clusters ha k (half_pos hd)
  obtain ⟨B,F,hB⟩ := clusters ha l (half_pos hd)
  have hx := mass_ge hA.pos
  have hy := mass_ge hB.pos
  let c := ε/(2*(mass A+mass B+1))
  have hc : 0 < c := by unfold c; positivity
  have eq : c*(2*(mass A+mass B+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨V,hv⟩ := balance ha hc hd s hA
    (show 2*c*(mass A+1) ≤ ε by linarith only [eq,mul_nonneg hc.le hy])
  obtain ⟨W,hw⟩ := balance ha hc hd s hB
    (show 2*c*(mass B+1) ≤ ε by linarith only [eq,mul_nonneg hc.le hx])
  exact ⟨c,V,W,E,F,hc,hv,hw⟩

theorem negative_mix {V W : Density} (hv : separated V) (hw : separated W)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    positive (-(mix V W t)) = mix (positive (-V)) (positive (-W)) t := by
  ext z
  change max (-((1-t)*V z + t*W z)) 0 =
    (1-t)*max (-V z) 0 + t*max (-W z) 0
  have h := sub_nonneg.mpr ht.2
  rcases le_total z.val (1/2) with hz|hz
  · have h₁ := hv.1 z hz
    have h₂ := hw.1 z hz
    have h₃ := add_nonneg (mul_nonneg h h₁) (mul_nonneg ht.1 h₂)
    rw [max_eq_right (neg_nonpos.mpr h₃),max_eq_right (neg_nonpos.mpr h₁),
      max_eq_right (neg_nonpos.mpr h₂)]
    ring
  · have h₁ := hv.2 z hz
    have h₂ := hw.2 z hz
    have h₃ := add_nonpos (mul_nonpos_of_nonneg_of_nonpos h h₁)
      (mul_nonpos_of_nonneg_of_nonpos ht.1 h₂)
    rw [max_eq_left (neg_nonneg.mpr h₃),max_eq_left (neg_nonneg.mpr h₁),
      max_eq_left (neg_nonneg.mpr h₂)]
    ring

theorem negative_of_mass {V : Density} (hv : 0 < mass (positive (-V))) :
    ∃ x, V x < 0 := by
  by_contra! h
  have e : positive (-V) = 0 := by
    ext x
    exact max_eq_right (neg_nonpos.mpr (h x))
  simp [e,mass] at hv

theorem trial_positive {a s ε c δ t : ℝ} {m k l : ℕ} {V W : Density}
    {E F : Submodule ℝ Space} (ha : 0 < a) (hc : 0 < c) (hd : δ < 1/2)
    (hv : Trial a s ε c δ k V E) (hw : Trial a s ε c δ l W F)
    (hk : m < k) (hl : m < l) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < rho (form a (mix V W t)) m := by
  letI := hv.finite
  letI := hw.finite
  have hK := continuous_vector ha
  have hb := test_bounded _ volume hK (mix V W t)
  have hs : 0 < c*(1/2-δ) := mul_pos hc (sub_pos.mpr hd)
  have h₁ := sub_nonneg.mpr ht.2
  rcases le_total t (1/2) with h|h
  · refine hs.trans_le (rho_lower hb E (by rw [hv.dim]; exact hk) ?_)
    intro u hu
    rw [mix,test_affine hK]
    have hlow := mul_le_mul_of_nonneg_left (hv.approx.lower u hu) h₁
    have hmin := mul_le_mul_of_nonneg_left (hw.approx.bounds hc.le u).1 ht.1
    have hpos := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h))
      (real_inner_self_nonneg (x := u))
    unfold form at hlow hmin
    linarith only [hlow,hmin,hpos]
  · refine hs.trans_le (rho_lower hb F (by rw [hw.dim]; exact hl) ?_)
    intro u hu
    rw [mix,test_affine hK]
    have hlow := mul_le_mul_of_nonneg_left (hw.approx.lower u hu) ht.1
    have hmin := mul_le_mul_of_nonneg_left (hv.approx.bounds hc.le u).1 h₁
    have hpos := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h))
      (real_inner_self_nonneg (x := u))
    unfold form at hlow hmin
    linarith only [hlow,hmin,hpos]

theorem small_delta {R : ℝ} (hR : 1 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ δ*(R+1) < 1 ∧ δ*(R+1) < R-1 := by
  have hp : 0 < R+1 := by linarith
  have h : 0 < min (1/2) (min (1/(R+1)) ((R-1)/(R+1))) :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (sub_pos.mpr hR) hp))
  obtain ⟨δ,hd,hu⟩ := exists_between h
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ hp,lt_div_iff₀ hp] at hu
  exact ⟨δ,hd,hu⟩

theorem bracket {a s ε c δ R : ℝ} {m n : ℕ} {V W : Density}
    {E F : Submodule ℝ Space} (ha : 0 < a) (hc : 0 < c) (hd : 0 < δ)
    (hR : 1 < R) (hn : m < n) (h₁ : δ*(R+1) < 1) (h₂ : δ*(R+1) < R-1)
    (hv : Trial a s ε c δ (m+1) V E) (hw : Trial a s ε c δ (n+1) W F) :
    ∃ t ∈ Icc (0:ℝ) 1, rho (form a (mix V W t)) m = R*rho (form a (mix V W t)) n := by
  letI := hv.finite
  letI := hw.finite
  have hR' := (zero_lt_one.trans hR).le
  have hδ := (mul_pos hc hd).le
  have loV := (hv.approx.complete_band hc.le hδ (n := m) (by rw [hv.dim]; omega)).1
  have hiV := hv.approx.beyond hδ (n := n) (by rw [hv.dim]; omega)
  have hiW := (hw.approx.complete_band hc.le hδ (n := m) (by rw [hw.dim]; omega)).2
  have loW := (hw.approx.complete_band hc.le hδ (n := n) (by rw [hw.dim]; omega)).1
  let g := fun t => R*rho (form a (mix V W t)) n - rho (form a (mix V W t)) m
  have hcont (k : ℕ) : Continuous (fun t => rho (form a (mix V W t)) k) :=
    (continuous_rho (continuous_vector ha) k).comp
      (show Continuous (mix V W) by unfold mix; fun_prop)
  have hg : Continuous g := (continuous_const.mul (hcont n)).sub (hcont m)
  have h₀ : g 0 < 0 := by
    simp only [g,mix,sub_zero,one_smul,zero_smul,add_zero]
    linarith only [loV,mul_le_mul_of_nonneg_left hiV hR',mul_lt_mul_of_pos_left h₁ hc]
  have h₃ : 0 < g 1 := by
    simp only [g,mix,sub_self,one_smul,zero_smul,zero_add]
    linarith only [hiW,mul_le_mul_of_nonneg_left loW hR',mul_lt_mul_of_pos_left h₂ hc]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨h₀.le,h₃.le⟩)
  exact ⟨t,ht,(sub_eq_zero.mp he).symm⟩

theorem ratio_recovery {a R ε : ℝ} {m n : ℕ} (ha : 0 < a) (hR : 1 < R)
    (hn : m < n) (s : ℝ) (he : 0 < ε) :
    ∃ W : Density, smoothCore W ∧ changes W ∧ mass W = s ∧ variation W = |s|+ε ∧
      0 < rho (form a W) n ∧ rho (form a W) m = R*rho (form a W) n := by
  obtain ⟨δ,hd,hd',h₁,h₂⟩ := small_delta hR
  obtain ⟨c,V,W,E,F,hc,hv,hw⟩ := two_trials ha he hd s (m+1) (n+1)
  obtain ⟨t,ht,eq⟩ := bracket ha hc hd hR hn h₁ h₂ hv hw
  have hp := trial_positive ha hc hd' hv hw (Nat.lt_succ_self m) (by omega) ht
  have hm : mass (mix V W t) = s := by
    rw [mix,mass_lin,hv.integral,hw.integral]
    ring
  have hb : mass (positive (-(mix V W t))) = (|s|+ε-s)/2 := by
    rw [negative_mix hv.split hw.split ht,mix,mass_lin,hv.negative,hw.negative]
    ring
  have hneg := negative_of_mass (V := mix V W t)
    (by rw [hb]; linarith [le_abs_self s])
  have hcost : variation (mix V W t) = |s|+ε := by
    linarith only [mass_split (mix V W t),variation_split (mix V W t),hm,hb]
  refine ⟨_,(hv.regular.smul _).add (hw.regular.smul _),
    ⟨exists_positive hp,hneg⟩,hm,hcost,?_,eq⟩
  rw [eq] at hp
  exact pos_of_mul_pos_right hp (zero_lt_one.trans hR).le

end Spectral.Dirichlet
