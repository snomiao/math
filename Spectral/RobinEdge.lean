import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The increasing transition from the negative region to the
region of small density. The origin is fixed by the derivative at infinity. -/
open MeasureTheory Filter Real Set
open scoped Topology
noncomputable section

namespace Spectral.RobinEdge

def V (x : ℝ) := x + exp (-x) - 1
def P (x : ℝ) := √(2*V x)
def A (x : ℝ) := ∫ t in (1:ℝ)..x, (P t)⁻¹

theorem Vpos {x : ℝ} (hx : 0 < x) : 0 < V x := by
  unfold V
  linarith only [add_one_lt_exp (neg_ne_zero.mpr hx.ne')]

theorem Ppos {x : ℝ} (hx : 0 < x) : 0 < P x :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (Vpos hx))

theorem Vder (x : ℝ) : HasDerivAt V (1-exp (-x)) x := by
  convert ((hasDerivAt_id' x).add (hasDerivAt_id' x).neg.exp).sub_const 1 using 1
  simp only [Pi.neg_apply]
  ring

theorem Pder {x : ℝ} (hx : 0 < x) :
    HasDerivAt P ((1-exp (-x))/P x) x := by
  have v := Vpos hx
  have h := ((Vder x).const_mul (2:ℝ)).sqrt
    (by change 2*V x ≠ 0; positivity)
  convert h using 1
  unfold P
  field_simp

theorem Pmono : StrictMonoOn P (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun x hx => (Pder hx).continuousAt.continuousWithinAt)
  intro x hx
  have h : (0:ℝ)<x := interior_subset hx
  rw [(Pder h).deriv]
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h))) (Ppos h)

theorem upper {x : ℝ} (hx : 0 < x) : P x ≤ x := by
  have hd (t : ℝ) : HasDerivAt (fun r => r^2-2*V r)
      (2*t-2*(1-exp (-t))) t := by
    simpa using ((hasDerivAt_id' t).pow 2).sub ((Vder t).const_mul 2)
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (f := fun r => r^2-2*V r)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (by
      intro t _
      rw [(hd t).deriv]
      linarith only [add_one_le_exp (-t)])
  have t := m (left_mem_Ici (a:=(0:ℝ))) (mem_Ici.mpr hx.le) hx.le
  have eq : V 0=0 := by simp [V]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hx.le, by linarith only [t,eq]⟩

theorem lower {x : ℝ} (hx : 0 < x) : x*exp (-x/2) ≤ P x := by
  have hd (t : ℝ) : HasDerivAt (fun r => 2*V r-r^2*exp (-r))
      (2*(1-exp (-t))-(2*t*exp (-t)+t^2*(-exp (-t)))) t := by
    simpa using ((Vder t).const_mul 2).sub
      (((hasDerivAt_id' t).pow 2).mul (hasDerivAt_id' t).neg.exp)
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (f := fun r => 2*V r-r^2*exp (-r))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (by
      intro t _
      rw [(hd t).deriv]
      have b := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
      rw [←exp_add,add_neg_cancel,exp_zero] at b
      linarith only [b,mul_nonneg (sq_nonneg t) (exp_pos (-t)).le])
  have t := m (left_mem_Ici (a:=(0:ℝ))) (mem_Ici.mpr hx.le) hx.le
  have eq : V 0=0 := by simp [V]
  apply (Real.le_sqrt (by positivity) (mul_nonneg (by norm_num) (Vpos hx).le)).mpr
  rw [mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le]
  linarith only [t,eq]

theorem Ader {x : ℝ} (hx : 0 < x) : HasDerivAt A (P x)⁻¹ x := by
  have c : ContinuousOn (fun t => (P t)⁻¹) (Ioi 0) :=
    fun t ht => ((Pder ht).continuousAt.inv₀ (Ppos ht).ne').continuousWithinAt
  have h : uIcc (1:ℝ) x ⊆ Ioi 0 :=
    fun _ hb => lt_of_lt_of_le (lt_min zero_lt_one hx) hb.1
  exact intervalIntegral.integral_hasDerivAt_right (c.mono h).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioi x hx) (c.continuousAt (Ioi_mem_nhds hx))

theorem Amono : StrictMonoOn A (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun x hx => (Ader hx).continuousAt.continuousWithinAt)
  intro x hx
  have h : (0:ℝ)<x := interior_subset hx
  rw [(Ader h).deriv]
  exact inv_pos.mpr (Ppos h)

theorem range_A (y : ℝ) : ∃ x ∈ Ioi (0:ℝ), A x = y := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => A x-log x) ((P t)⁻¹-t⁻¹) t :=
    (Ader ht).sub (hasDerivAt_log ht.ne')
  have hm := monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    (f := fun x => A x-log x)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      have h : 0 < x := interior_subset hx
      rw [(hd x h).deriv]
      apply sub_nonneg.mpr
      simpa only [one_div] using one_div_le_one_div_of_le (Ppos h) (upper h))
  let a := exp (min y 0)
  let b := exp (max y 0)
  have ap : 0 < a := exp_pos _
  have a1 : a ≤ 1 := exp_le_one_iff.mpr (min_le_right _ _)
  have b1 : 1 ≤ b := one_le_exp_iff.mpr (le_max_right _ _)
  have bp := zero_lt_one.trans_le b1
  have ea : A 1=0 := by simp [A]
  have ha := hm (mem_Ioi.mpr ap) (mem_Ioi.mpr zero_lt_one) a1
  have hb := hm (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr bp) b1
  simp only [a,b,ea,log_one,log_exp] at ha hb
  have h : Icc a b ⊆ Ioi 0 := fun _ ht => ap.trans_le ht.1
  have c : ContinuousOn A (Icc a b) :=
    fun x hx => (Ader (h hx)).continuousAt.continuousWithinAt
  have m : y ∈ Icc (A a) (A b) := by
    unfold a b
    exact ⟨by linarith only [ha,min_le_left y (0:ℝ)],
           by linarith only [hb,le_max_left y (0:ℝ)]⟩
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (a1.trans b1) c m
  exact ⟨x,h hx,e⟩

def solution (y : ℝ) := (range_A y).choose

theorem solpos (y : ℝ) : 0 < solution y := (range_A y).choose_spec.1

theorem right_inv (y : ℝ) : A (solution y)=y := (range_A y).choose_spec.2

theorem left_inv {x : ℝ} (hx : 0 < x) : solution (A x) = x :=
  Amono.injOn (solpos _) hx (right_inv _)

theorem solmono : StrictMono solution := by
  intro x y he
  exact (Amono.lt_iff_lt (solpos x) (solpos y)).mp (by rwa [right_inv,right_inv])

theorem sol_cont (y : ℝ) : ContinuousAt solution y := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : b ≤ 0
    · exact Eventually.of_forall (fun t => h.trans_lt (solpos t))
    have e : A b < y := (Amono (not_le.mp h) (solpos y) hb).trans_eq (right_inv _)
    filter_upwards [Ioi_mem_nhds e] with t ht
    exact (left_inv (not_le.mp h)).symm.trans_lt (solmono ht)
  · intro b hb
    have h := (solpos y).trans hb
    have e : y < A b := (right_inv _).symm.trans_lt (Amono (solpos y) h hb)
    filter_upwards [Iio_mem_nhds e] with t ht
    exact (solmono ht).trans_eq (left_inv h)

theorem sol_der (y : ℝ) : HasDerivAt solution (P (solution y)) y := by
  simpa using HasDerivAt.of_local_left_inverse (sol_cont y)
    (Ader (solpos y)) (inv_ne_zero (Ppos (solpos y)).ne')
    (Eventually.of_forall right_inv)

def phase (t : ℝ) := P t-A t

theorem phase_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt phase (-(exp (-x)/P x)) x := by
  convert (Pder hx).sub (Ader hx) using 1
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem phase_limit : ∃ d : ℝ, Tendsto phase atTop (𝓝 d) := by
  have pos {x : ℝ} (hx : x ∈ Ici (1:ℝ)) : 0 < x := zero_lt_one.trans_le hx
  have anti : AntitoneOn phase (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
      (fun _ hx => (phase_der (pos hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (phase_der (pos (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := pos (interior_subset hx)
    rw [(phase_der h).deriv]
    exact neg_nonpos.mpr (div_pos (exp_pos _) (Ppos h)).le
  let F (x : ℝ) := phase x-exp (-x)/P 1
  have hd (x : ℝ) (h : 0 < x) :
      HasDerivAt F (-(exp (-x)/P x) + exp (-x)/P 1) x := by
    convert (phase_der h).sub ((hasDerivAt_id' x).neg.exp.div_const (P 1)) using 1
    simp [neg_div]
  have inc : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ))
      (fun x hx => (hd x (pos hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (pos (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := pos (interior_subset hx)
    rw [(hd x h).deriv]
    have t := Pmono.monotoneOn (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr h) (mem_Ici.mp (interior_subset hx))
    linarith only [div_le_div_of_nonneg_left (exp_pos (-x)).le (Ppos zero_lt_one) t]
  let B (x : ℝ) := phase (max 1 x)
  have m : Antitone B := fun _ _ h => anti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
    (max_le_max_left _ h)
  have hb : BddBelow (range B) := by
    refine ⟨F 1,?_⟩
    rintro z ⟨x,rfl⟩
    apply (inc (mem_Ici.mpr (le_refl 1)) (mem_Ici.mpr (le_max_left 1 x)) (le_max_left 1 x)).trans
    exact sub_le_self _ (div_pos (exp_pos _) (Ppos zero_lt_one)).le
  refine ⟨_,(tendsto_atTop_ciInf m hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [B,max_eq_right hx]

theorem sol_top : Tendsto solution atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  by_cases h : 0 < b
  · filter_upwards [eventually_ge_atTop (A b)] with t ht
    exact (left_inv h).symm.trans_le (solmono.monotone ht)
  exact Eventually.of_forall (fun t => (not_lt.mp h).trans (solpos t).le)

theorem sol_bot : Tendsto solution atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b h => Eventually.of_forall fun t => h.trans (solpos t),?_⟩
  intro b h
  filter_upwards [eventually_lt_atBot (A b)] with t ht
  exact (solmono ht).trans_eq (left_inv h)

def offset := phase_limit.choose

theorem offset_limit : Tendsto (fun x => P (solution x)-x) atTop (𝓝 offset) := by
  have h := phase_limit.choose_spec.comp sol_top
  simpa [Function.comp_def,phase,right_inv,offset] using h

private theorem toTop (a : ℝ) : Tendsto (fun x => x+a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b-a)] with x hx
  linarith

private theorem toBot (a : ℝ) : Tendsto (fun x => x-a) atBot atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_le_atBot (b+a)] with x hx
  linarith

def profile (x : ℝ) := solution (x-offset)

/-- The origin is determined by the linear asymptote of the derivative. -/
structure Profile (u v : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < u x
  increasing : ∀ x, 0 ≤ v x
  first : ∀ x, HasDerivAt u (v x) x
  second : ∀ x, HasDerivAt v (1-exp (-u x)) x
  left : Tendsto u atBot (𝓝 0)
  flat : Tendsto v atBot (𝓝 0)
  right : Tendsto (fun x => v x - x) atTop (𝓝 0)

theorem normalize : Profile profile (P ∘ profile) := by
  have hp (x : ℝ) : 0 < profile x := solpos _
  have hd (x : ℝ) : HasDerivAt profile (P (profile x)) x := by
    simpa [profile,Function.comp_def] using
      (sol_der (x-offset)).comp x ((hasDerivAt_id' x).sub_const offset)
  have hl : Tendsto profile atBot (𝓝 0) :=
    sol_bot.comp (toBot offset)
  refine ⟨hp,fun x => (Ppos (hp x)).le,hd,?_,hl,?_,?_⟩
  · intro x
    convert (Pder (hp x)).comp x (hd x) using 1
    exact (div_mul_cancel₀ _ (Ppos (hp x)).ne').symm
  · have t : Tendsto P (𝓝 0) (𝓝 0) := by
      have T : Tendsto P (𝓝 0) (𝓝 (P 0)) := ((Vder 0).continuousAt.const_mul 2).sqrt
      have Pzero : P 0 = 0 := by simp [P,V]
      rwa [Pzero] at T
    exact t.comp hl
  · have h := (offset_limit.comp (toTop (-offset))).sub_const offset
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards with x
    simp only [Function.comp_apply,profile,sub_eq_add_neg]
    ring

theorem energy {u v : ℝ → ℝ} (h : Profile u v) (x : ℝ) : v x = P (u x) := by
  let E (t : ℝ) := v t ^ 2-2*V (u t)
  have hd (t : ℝ) : HasDerivAt E 0 t := by
    convert ((h.second t).pow 2).sub (((Vder (u t)).comp t (h.first t)).const_mul 2) using 1
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  have ht := (h.flat.pow 2).sub (((Vder 0).continuousAt.tendsto.comp h.left).const_mul (2:ℝ))
  have ht' : Tendsto E atBot (𝓝 0) := by
    simpa [E,Function.comp_def,V] using ht
  have he : E x = 0 :=
    tendsto_nhds_unique
      (show Tendsto E atBot (𝓝 (E x)) from
        tendsto_const_nhds.congr' (Eventually.of_forall fun t => hc x t)) ht'
  change v x ^ 2 - 2*V (u x) = 0 at he
  rw [P,←sub_eq_zero.mp he,Real.sqrt_sq (h.increasing x)]

theorem unique {u v : ℝ → ℝ} (h : Profile u v) : u = profile := by
  let B (x : ℝ) := A (u x)-x
  have hd (x : ℝ) : HasDerivAt B 0 x := by
    convert ((Ader (h.pos x)).comp x (h.first x)).sub (hasDerivAt_id' x) using 1
    rw [energy h x,inv_mul_cancel₀ (Ppos (h.pos x)).ne',sub_self]
  have hc := is_const_of_deriv_eq_zero
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
  have eq (x : ℝ) : u x = solution (x+B 0) := by
    have hb : A (u x) = x+B 0 := by
      rw [←hc x 0]
      unfold B
      ring
    exact (left_inv (h.pos x)).symm.trans (congrArg solution hb)
  have ht : Tendsto (fun x => v x - x) atTop (𝓝 (offset+B 0)) := by
    have t := (offset_limit.comp (toTop (B 0))).add_const (B 0)
    apply t.congr'
    filter_upwards with x
    rw [energy h x,eq x]
    simp only [Function.comp_apply]
    ring
  have hb := tendsto_nhds_unique ht h.right
  funext x
  rw [eq x]
  exact congrArg solution (by linarith : x+B 0=x-offset)

def moment (x : ℝ) := x*exp (-x)/P x

theorem moment_bounds {x : ℝ} (hx : 0 < x) :
    exp (-x) ≤ moment x ∧ moment x ≤ exp (-x/2) := by
  unfold moment
  constructor
  · apply (le_div_iff₀ (Ppos hx)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (upper hx) (exp_pos _).le
  · apply (div_le_iff₀ (Ppos hx)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left (lower hx) (exp_pos _).le)
    rw [←mul_assoc,mul_comm (exp _),mul_assoc,←Real.exp_add]
    exact le_of_eq (by ring_nf)

theorem finite_moment : IntegrableOn moment (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (a := (-1:ℝ)/2) (by norm_num) 0
  have hc : ContinuousOn moment (Ioi 0) := by
    intro x hx
    exact (((hasDerivAt_id' x).continuousAt.mul (hasDerivAt_id' x).neg.exp.continuousAt).div
       (Pder hx).continuousAt (Ppos hx).ne').continuousWithinAt
  apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  obtain ⟨l,r⟩ := moment_bounds hx
  rw [Real.norm_eq_abs,abs_of_nonneg ((exp_pos _).le.trans l)]
  convert r using 2
  ring

/-- The mass on the right of a cut less the deficit on its left is
minus the coordinate of the cut. The left integral uses reversed distance. -/
theorem signed_area {u v : ℝ → ℝ} (h : Profile u v) (c : ℝ) :
    (∫ x in Ioi c, exp (-u x)) -
      (∫ x in Ioi (0:ℝ), 1-exp (-u (c-x))) = -c := by
  have left : Tendsto (fun x => c-x) atTop atBot := by
    refine tendsto_atBot.mpr (fun b => ?_)
    filter_upwards [eventually_ge_atTop (c-b)] with x hx
    linarith
  have hl : Tendsto (fun x => -v (c-x)) atTop (𝓝 0) := by
    simpa using (h.flat.comp left).neg
  have dl (x : ℝ) : HasDerivAt (fun y => -v (c-y)) (1-exp (-u (c-x))) x := by
    simpa [Function.comp_def] using
      ((h.second (c-x)).comp x ((hasDerivAt_id' x).const_sub c)).neg
  have pl (x : ℝ) : 0 ≤ 1-exp (-u (c-x)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (h.pos _).le))
  have al := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ))
    (g' := fun x => 1-exp (-u (c-x))) (fun x _ => dl x) (fun x _ => pl x) hl
  have hr : Tendsto (fun x => x-v x) atTop (𝓝 0) := by simpa using h.right.neg
  have dr (x : ℝ) : HasDerivAt (fun y => y-v y) (exp (-u x)) x := by
    simpa using (hasDerivAt_id' x).sub (h.second x)
  have ar := integral_Ioi_of_hasDerivAt_of_nonneg' (a := c)
    (g' := fun x => exp (-u x)) (fun x _ => dr x) (fun _ _ => (exp_pos _).le) hr
  rw [ar,al,sub_zero]
  ring

theorem profile_image : profile '' univ = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    exact normalize.pos x
  · intro h
    refine ⟨A y+offset,mem_univ _,?_⟩
    rw [profile,add_sub_cancel_right,left_inv h]

/-- The entropy integral calculated by changing from distance to potential. -/
theorem entropy :
    Integrable (fun x => profile x*exp (-profile x)) ∧
    (∫ x, profile x*exp (-profile x)) = ∫ v in Ioi 0, moment v := by
  have d : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt profile
      ((P ∘ profile) x) univ x := fun x _ => (normalize.first x).hasDerivWithinAt
  have i : InjOn profile univ := by
    intro a _ b _ h
    exact sub_left_inj.mp (solmono.injective h)
  have t : (fun x => |(P ∘ profile) x| • moment (profile x)) =
      fun x => profile x*exp (-profile x) := by
    funext x
    have hp := Ppos (normalize.pos x)
    rw [Function.comp_apply,abs_of_pos hp,smul_eq_mul,moment]
    field_simp
  have im := integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ d i moment
  rw [profile_image,t,integrableOn_univ] at im
  refine ⟨im.mp finite_moment,?_⟩
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ d i moment
  rw [profile_image,t,setIntegral_univ] at e
  exact e.symm

end Spectral.RobinEdge
