import Spectral.CapPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The high-mean limit in quantile coordinates. Square-integrable
quantiles may have jumps and need only obey the spacing inequality
in the open interval. The passage from spectra to this functional
is an analytic input proved in the manuscript. -/
noncomputable section
open Set MeasureTheory Filter
namespace Spectral.Shape

variable {d m : ℝ} {Q : ℝ → ℝ}

def profile (m h v : ℝ) : ℝ := (v-m/2)/h

def energy (m d : ℝ) (Q : ℝ → ℝ) : ℝ :=
  ∫ v in 0..m, d*(Q v)^2-(2*v-m)*Q v

/-- Cap two in mass coordinates. -/
def Spaced (m : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioo 0 m, ∀ v ∈ Ioo 0 m, u ≤ v → (v-u)/2 ≤ Q v-Q u

theorem spaced_of_inverse {F : ℝ → ℝ} (inc : Monotone F)
    (bound : ∀ x y, x ≤ y → F y-F x ≤ 2*(y-x))
    (inv : ∀ u ∈ Ioo 0 m, F (Q u) = u) : Spaced m Q := by
  intro u hu v hv h
  rcases h.eq_or_lt with e|e
  · simp [e]
  have h' : Q u ≤ Q v := by
    by_contra! k
    have := inc k.le
    rw [inv u hu,inv v hv] at this
    exact e.not_ge this
  have hh := bound _ _ h'
  rw [inv u hu,inv v hv] at hh
  linarith

theorem profile_spaced (m : ℝ) (hd : 0 < d) :
    Spaced m (profile m (min d 2)) := by
  intro u _ v _ h
  have hm : 0 < min d 2 := lt_min hd (by norm_num)
  unfold profile
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hm (min_le_right _ _)

theorem centered {g : ℝ → ℝ} (hm : 0 < m) (hg : IntervalIntegrable g volume 0 m)
    (inc : MonotoneOn g (Ioo 0 m)) :
    0 ≤ ∫ v in 0..m, (v-m/2)*g v := by
  have hc : Continuous (fun v : ℝ => v-m/2) := by fun_prop
  have h0 : m/2 ∈ Ioo (0:ℝ) m := ⟨by linarith,by linarith⟩
  have test : ∀ v ∈ Ioo 0 m, (v-m/2)*g (m/2) ≤ (v-m/2)*g v := by
    intro v hv
    rcases le_total (m/2) v with h|h
    · exact mul_le_mul_of_nonneg_left (inc h0 hv h) (sub_nonneg.mpr h)
    exact mul_le_mul_of_nonpos_left (inc hv h0 h) (sub_nonpos.mpr h)
  have comp := intervalIntegral.integral_mono_on_of_le_Ioo hm.le
    ((hc.intervalIntegrable 0 m).mul_const (g (m/2))) (hg.continuousOn_mul hc.continuousOn) test
  have id : (∫ v in 0..m, v-m/2) = 0 := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      intervalIntegrable_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [intervalIntegral.integral_mul_const,id,zero_mul] at comp
  exact comp

private theorem diff_square {f : ℝ → ℝ}
    (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m) (hf : Continuous f) :
    IntervalIntegrable (fun v => (Q v-f v)^2) volume 0 m := by
  have a := hq.mul_continuousOn (g := fun v => 2*f v) (by fun_prop)
  convert (hq2.sub a).add ((hf.pow 2).intervalIntegrable 0 m) using 1
  funext v
  ring

theorem expand (d h : ℝ) (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m) :
    energy m d Q - energy m d (profile m h) =
      d*(∫ v in 0..m, (Q v-profile m h v)^2)+
      2*(d/h-1)*(∫ v in 0..m, (v-m/2)*(Q v-profile m h v)) := by
  have hp : Continuous (profile m h) := by unfold profile; fun_prop
  have c : Continuous (fun v : ℝ => d*(profile m h v)^2-(2*v-m)*profile m h v) :=
    by fun_prop
  have pre := (hq2.const_mul d).sub
    (hq.continuousOn_mul (g := fun v => 2*v-m) (by fun_prop))
  have post := ((hq.sub (hp.intervalIntegrable 0 m)).continuousOn_mul
    (g := fun v => v-m/2) (by fun_prop)).const_mul (2*(d/h-1))
  unfold energy
  rw [← intervalIntegral.integral_sub pre (c.intervalIntegrable 0 m),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((diff_square hq hq2 hp).const_mul d) post]
  apply intervalIntegral.integral_congr
  intro v _
  unfold profile
  simp only [div_eq_mul_inv]
  ring

theorem shape_bound (hd : 0 < d) (hm : 0 < m)
    (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m)
    (hs : Spaced m Q) :
    d*(∫ v in 0..m, (Q v-profile m (min d 2) v)^2) ≤
      energy m d Q-energy m d (profile m (min d 2)) := by
  rw [expand d _ hq hq2]
  apply le_add_of_nonneg_right
  rcases le_total d 2 with h|h
  · simp [min_eq_left h,hd.ne']
  rw [min_eq_right h]
  apply mul_nonneg (by linarith : 0 ≤ 2*(d/2-1))
  apply centered hm (hq.sub ((show Continuous (profile m 2) by
    unfold profile; fun_prop).intervalIntegrable 0 m))
  intro u hu v hv huv
  unfold profile
  linarith only [hs u hu v hv huv]

/-- The minimizer is unique almost everywhere, even for quantiles
that are unbounded at one or both ends. -/
theorem shape_equality (hd : 0 < d) (hm : 0 < m)
    (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m)
    (hs : Spaced m Q) (le : energy m d Q ≤ energy m d (profile m (min d 2))) :
    Q =ᵐ[volume.restrict (Ioc 0 m)] profile m (min d 2) := by
  have hp : Continuous (profile m (min d 2)) := by unfold profile; fun_prop
  have hi := diff_square hq hq2 hp
  have hn : (0:ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 m)]
      (fun v => (Q v-profile m (min d 2) v)^2) :=
    ae_of_all _ (fun v => sq_nonneg _)
  have eq : (∫ v in 0..m, (Q v-profile m (min d 2) v)^2) = 0 := by
    apply le_antisymm
    · apply nonpos_of_mul_nonpos_right _ hd
      exact (shape_bound hd hm hq hq2 hs).trans (sub_nonpos.mpr le)
    exact intervalIntegral.integral_nonneg hm.le (fun v _ => sq_nonneg _)
  have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hm.le hn hi).mp eq
  filter_upwards [h] with v hv
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

private def row (Q : ℝ → ℝ) (x y : ℝ) :=
  (Iio x).indicator (fun _ => Q x) y-(Ioi x).indicator (fun _ => Q x) y

private theorem row_int {x : ℝ} (h : x ∈ Ioo 0 m) (Q : ℝ → ℝ) :
    (∫ y in Ioo 0 m, row Q x y) = (2*x-m)*Q x := by
  let μ := volume.restrict (Ioo 0 m)
  have hi : Integrable (fun _ => Q x) μ := integrable_const _
  unfold row
  rw [integral_sub (hi.indicator measurableSet_Iio) (hi.indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioi]
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Iio,Measure.restrict_restrict measurableSet_Ioi,
    Iio_inter_Ioo,Ioi_inter_Ioo,min_eq_left h.2.le,max_eq_left h.1.le,setIntegral_const,
    setIntegral_const,Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr h.1.le),max_eq_left (sub_nonneg.mpr h.2.le),
    smul_eq_mul,smul_eq_mul]
  ring

private theorem row_pair {x y : ℝ} (hx : x ∈ Ioo 0 m) (hy : y ∈ Ioo 0 m)
    (hs : Spaced m Q) :
    |Q x-Q y| = row Q x y + row Q y x := by
  rcases lt_trichotomy x y with h|h|h
  · have h' : Q x-Q y ≤ 0 := by linarith only [hs x hx y hy h.le,h]
    rw [abs_of_nonpos h']
    simp [row,indicator, h, h.not_gt]
    ring
  · subst y
    simp [row,indicator]
  have h' : 0 ≤ Q x-Q y := by linarith only [hs y hy x hx h.le,h]
  rw [abs_of_nonneg h']
  simp [row,indicator, h, h.not_gt]
  ring

/-- Pairwise distance becomes a linear functional of the quantile.
The argument uses Fubini, without assuming that Q is bounded. -/
theorem pair_distance (hm : 0 < m) (hq : IntervalIntegrable Q volume 0 m)
    (hs : Spaced m Q) :
    (∫ x in Ioo 0 m, ∫ y in Ioo 0 m, |Q x-Q y|) =
      2*(∫ v in 0..m, (2*v-m)*Q v) := by
  let μ := volume.restrict (Ioo 0 m)
  have i : Integrable Q μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mp hq).mono_set
      Ioo_subset_Ioc_self
  have a := i.comp_fst μ
  have hi : Integrable (Function.uncurry (row Q)) (μ.prod μ) := by
    convert (a.indicator (measurableSet_lt measurable_snd measurable_fst)).sub
      (a.indicator (measurableSet_lt measurable_fst measurable_snd)) using 1
  have mem : ∀ᵐ x ∂μ, x ∈ Ioo 0 m := ae_restrict_mem measurableSet_Ioo
  have ea : (∫ x, ∫ y, row Q x y ∂μ ∂μ) = ∫ v in 0..m, (2*v-m)*Q v := by
    rw [intervalIntegral.integral_of_le hm.le,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (mem.mono fun x hx => row_int hx Q)
  have eb := integral_integral_swap hi
  rw [two_mul,← ea]
  conv_rhs => rhs; rw [eb]
  have il : Integrable (fun x => ∫ y, row Q x y ∂μ) μ := hi.integral_prod_left
  have ir : Integrable (fun x => ∫ y, row Q y x ∂μ) μ := hi.integral_prod_right
  rw [← integral_add il ir]
  apply integral_congr_ae
  filter_upwards [mem,hi.prod_right_ae,hi.prod_left_ae] with x hx a₁ a₂
  change Integrable (fun y => row Q x y) μ at a₁
  change Integrable (fun y => row Q y x) μ at a₂
  rw [← integral_add a₁ a₂]
  exact integral_congr_ae (mem.mono fun y hy => row_pair hx hy hs)

/-- Hence this is the full quadratic confinement minus the
interaction energy, in mass coordinates. -/
theorem interaction_energy (d : ℝ) (hm : 0 < m)
    (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m)
    (hs : Spaced m Q) :
    energy m d Q = d*(∫ v in 0..m, Q v^2)-
      (∫ x in Ioo 0 m, ∫ y in Ioo 0 m, |Q x-Q y|)/2 := by
  rw [energy,pair_distance hm hq hs,intervalIntegral.integral_sub (hq2.const_mul d)
    (hq.continuousOn_mul (g := fun v => 2*v-m) (by fun_prop)),intervalIntegral.integral_const_mul]
  ring

theorem profile_energy (m d h : ℝ) :
    energy m d (profile m h) = m^3/12*(d/h^2-2/h) := by
  have c : Continuous (fun v : ℝ => v^2-m*v) := by fun_prop
  have calc_sq : (∫ v in 0..m, v^2-m*v+m^2/4) = m^3/12 := by
    rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub ((continuous_id'.pow 2).intervalIntegrable _ _)
        ((continuous_id'.intervalIntegrable _ _).const_mul m),
      intervalIntegral.integral_const_mul,integral_pow,integral_id,
      intervalIntegral.integral_const,smul_eq_mul]
    norm_num
    ring
  rw [energy,← calc_sq,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  unfold profile
  simp only [div_eq_mul_inv]
  ring

theorem translation (d t : ℝ)
    (hq : IntervalIntegrable Q volume 0 m)
    (hq2 : IntervalIntegrable (fun v => Q v^2) volume 0 m) :
    energy m d (fun v => Q v-t) =
      energy m d Q + m*d*t^2-2*d*t*(∫ v in 0..m, Q v) := by
  have zero : (∫ v in 0..m, (2*v-m)*t) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((continuous_id'.intervalIntegrable _ _).const_mul 2)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have c : Continuous (fun v : ℝ => (2*v-m)*t) := by fun_prop
  have i := (hq2.const_mul d).sub
    (hq.continuousOn_mul (g := fun v => 2*v-m) (by fun_prop))
  have j : m*d*t^2 = ∫ _ in 0..m, d*t^2 := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  unfold energy
  rw [j,← intervalIntegral.integral_add i intervalIntegrable_const,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i.add intervalIntegrable_const) (hq.const_mul (2*d*t)),
    ← add_zero (∫ v in 0..m, d*(Q v)^2-(2*v-m)*Q v+d*t^2-2*d*t*Q v)]
  conv_rhs => rhs; rw [← zero]
  rw [← intervalIntegral.integral_add
      ((i.add intervalIntegrable_const).sub (hq.const_mul (2*d*t))) (c.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro v _
  ring

/-- A single translation shared by all the cells, at unit total mass. -/
theorem common_shift {q : ℕ} {F : Fin q → ℝ → ℝ} {b w : Fin q → ℝ}
    (d t : ℝ) (mass : ∑ j, w j = 1)
    (law : ∀ j s, F j s = F j 0+w j*d*s^2-2*d*s*b j) :
    (∑ j, F j t) - (∑ j, F j (∑ i, b i)) = d*(t-∑ i, b i)^2 := by
  have formula (s : ℝ) : ∑ j, F j s = (∑ j, F j 0)+d*s^2-2*d*s*(∑ j, b j) := by
    calc
      _ = ∑ j, (F j 0+w j*d*s^2-2*d*s*b j) := Finset.sum_congr rfl fun j _ => law j s
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          ← Finset.sum_mul,← Finset.sum_mul,mass,one_mul]
  rw [formula,formula (∑ i, b i)]
  ring

/-- The circular primitive is obtained by minimizing over its
additive constant. Only the mean of the cumulative sums is needed. -/
theorem center {q : ℕ} (P : Fin q → ℝ) (t b : ℝ) (hb : ∑ j, P j = q*b) :
    (∑ j, (P j-t)^2) = (∑ j, (P j-b)^2) + q*(t-b)^2 := by
  have ex (x : ℝ) : (∑ j, (P j-x)^2) = (∑ j, P j^2)-2*x*(q*b)+q*x^2 := by
    calc
      _ = ∑ j, (P j^2-2*x*P j+x^2) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hb]
        simp
  rw [ex,ex b]
  ring

end Spectral.Shape
