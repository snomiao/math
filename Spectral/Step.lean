import Spectral.Half

/-! Sup-norm steps. The equations for the profiles and the two
matched eigenvalues are analytic inputs. The sign, growth and
uniqueness arguments are independent of the numerical enclosures. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Spectral.Step

/-- Pointwise flux identity after elimination of the weight derivatives. -/
theorem flux (a A T W m p : ℝ) :
    m*((A-a^2)*m-(T*A-a^2)*p) +
      (A-a^2)*(a^2-T*W-m^2)-(T*A-a^2)*(a^2-W-p^2) =
      -((T-1)*a^2*(A-W)+(T*A-a^2)*p*(m-p)) := by ring

/-- Integrate up to a Neumann peak. -/
theorem comparison {L x a A T : ℝ} {W m p y : ℝ → ℝ}
    (hx : x < L) (ht : 1 < T) (ha : a^2 < A)
    (bound : ∀ t ∈ Icc x L, W t ≤ A)
    (height : ∀ t ∈ Icc x L, 0 ≤ y t) (pos : 0 < y x)
    (order : ∀ t ∈ Icc x L, 0 ≤ p t ∧ p t ≤ m t)
    (integrated : (∫ t in x..L, y t*((T-1)*a^2*(A-W t)
      +(T*A-a^2)*p t*(m t-p t))) = y x*((A-a^2)*m x-(T*A-a^2)*p x)) :
    (T*A-a^2)*p x ≤ (A-a^2)*m x := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ pos
  rw [← integrated]
  have ap := (sq_nonneg a).trans_lt ha
  have jp := sub_pos.mpr (ha.trans (lt_mul_of_one_lt_left ap ht))
  refine intervalIntegral.integral_nonneg hx.le ?_
  intro t h
  obtain ⟨hp,pm⟩ := order t h
  have hw := sub_nonneg.mpr (bound t h)
  have tm := sub_nonneg.mpr ht.le
  have mp := sub_nonneg.mpr pm
  exact mul_nonneg (height t h) (by positivity)

theorem terminal {m p k j : ℝ} (hp : 0 < p) (hm : p < m) (h : j*p ≤ k*m) :
    0 < m-p+k/p-j/m := by
  have le := (div_le_div_iff₀ (hp.trans hm) hp).mpr h
  linarith only [hm,le]

theorem negative_arc {a T A u p Z : ℝ} (ht : 1 < T)
    (hA : 0 < A) (hu : 0 < u) (hp : 0 ≤ p) (hz : 0 < Z) :
    0 < 4*(a^2+T*A)*Z+8*(T-1)*A*u*p := by
  have h := sub_pos.mpr ht
  have t : 0 < T := by linarith
  positivity

/-- Contact equation with u(0) = 1. The relation `force` comes
from the second derivative of the constant switching function. -/
theorem density {T a D W d v r : ℝ} (hd : 0 < D)
    (defn : D = 1-T*(T-1)*v)
    (energy : D*r = d-a^2*(T-1)*v)
    (force : W*D = a^2-T*r) :
    W = (a^2-T*d)/D^2 := by
  apply (eq_div_iff (sq_pos_of_pos hd).ne').mpr
  linarith only [congrArg (· * D) force,congrArg (T * ·) energy,
    congrArg (a^2 * ·) defn]

/-- The angular threshold and the DN estimate suffice to exclude
the zero-mean branch at every reduced background up to 1/2. -/
theorem zero_mean {A B : ℝ} (ht : 27*A/8 ≤ B) (hb : (15/8:ℝ)^2 ≤ B) :
    987/100 < 4*(B-A) := by linarith

theorem ground_rate {v U p dU : ℝ} (hv : v ≤ 9/50)
    (hu : 1-2*v ≤ U) (hp : p ≤ 1/30)
    (hd : -2-2*p*U ≤ dU) : (2-dU)/U < 7 := by
  have h : 0 < U := by linarith
  apply (div_lt_iff₀ h).mpr
  linarith only [hu,hd,hv,mul_le_mul_of_nonneg_right hp h.le]

theorem coth_speed {v m : ℝ} (hp : 0 < v) (hv : v ≤ 9/50)
    (hd : m ≤ 4-1/v^2+80*v^3/3) : m < -(86/100)/v^2 := by
  refine hd.trans_lt ?_
  have h₂ : v^2 ≤ (9/50:ℝ)^2 := by gcongr
  have h₅ : v^5 ≤ (9/50:ℝ)^5 := by gcongr
  field_simp
  linarith only [h₂,h₅]

theorem upper_rate {v Y H m dm dY : ℝ} (hp : 0 < v) (hv : v ≤ 9/50)
    (hy : 0 < Y) (hm : 0 < m) (hh : 0 < H) (cap : m < (105/100)/v)
    (speed : dm < -(86/100)/v^2) (mass : Y ≤ (3/5)*H*m^2)
    (hd : dY ≤ H*m*dm) : 7 < (2-dY)/Y := by
  have neg : 7*(3/5)*m < -dm := by
    have step : 7*(3/5)*((105/100)/v) < (86/100)/v^2 := by
      field_simp
      linarith
    rw [neg_div] at speed
    exact (mul_lt_mul_of_pos_left cap (by norm_num : (0:ℝ)<7*(3/5))).trans
      (step.trans (lt_neg.mpr speed))
  apply (lt_div_iff₀ hy).mpr
  linarith only [mass,hd,mul_lt_mul_of_pos_left neg (mul_pos hh hm)]


/-- Differentiate the matched velocity. -/
theorem velocity {A U : ℝ → ℝ} {x dU : ℝ}
    (hu : 0 < U x) (da : HasDerivAt A (2*A x/U x) x)
    (du : HasDerivAt U dU x) :
    HasDerivAt (fun s => 2*A s/U s) ((2-dU)/U x*(2*A x/U x)) x := by
  convert (da.const_mul (2:ℝ)).div du hu.ne' using 1
  field_simp

/-- A comparison of the two proportional growth rates gives a
strictly increasing quotient of the two velocities. -/
theorem quotient {a b : ℝ → ℝ} {u v x : ℝ}
    (ha : 0 < a x) (hb : 0 < b x) (h : u < v)
    (da : HasDerivAt a (u*a x) x) (db : HasDerivAt b (v*b x) x) :
    0 < deriv (fun t => b t/a t) x := by
  have d := (db.div da ha.ne').deriv
  change deriv (fun t => b t/a t) x = _ at d
  rw [d]
  apply div_pos _ (sq_pos_of_pos ha)
  linarith only [mul_lt_mul_of_pos_right h (mul_pos ha hb)]

/-- A continuous gap with a strictly growing velocity quotient has
one strict minimum if the first derivative is negative at zero and
the right endpoint gives a larger gap. No numerical bracket is needed. -/
theorem switch {a b G : ℝ → ℝ} {L : ℝ} (hl : 0 < L)
    (ca : ContinuousOn a (Icc 0 L)) (cb : ContinuousOn b (Icc 0 L))
    (cg : ContinuousOn G (Icc 0 L)) (ha : ∀ x ∈ Icc 0 L, 0 < a x)
    (d : ∀ x ∈ Ioo 0 L, HasDerivAt G (b x-a x) x)
    (inc : ∀ x ∈ Ioo 0 L, 0 < deriv (fun t => b t/a t) x)
    (start : b 0 < a 0) (finish : G 0 < G L) :
    ∃ c ∈ Ioo 0 L, b c = a c ∧
      (∀ x ∈ Icc 0 L, b x = a x → x = c) ∧
      (∀ x ∈ Icc 0 L, x ≠ c → G c < G x) := by
  let f := fun x => b x / a x
  have cf : ContinuousOn f (Icc 0 L) := cb.div ca (fun x h => (ha x h).ne')
  have mono : StrictMonoOn f (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 L) cf
    rw [interior_Icc]
    exact inc
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope G (fun t => b t-a t) hl cg d
  have start' : f 0 < 1 := (div_lt_one (ha 0 (left_mem_Icc.mpr hl.le))).mpr start
  have hit : 1 < f x :=
    (one_lt_div (ha x (Ioo_subset_Icc_self hx))).mpr
      (sub_pos.mp (eq.symm ▸ div_pos (sub_pos.mpr finish) (sub_pos.mpr hl) :
        0 < b x-a x))
  obtain ⟨c,hc,hc'⟩ := intermediate_value_Icc hx.1.le
    (cf.mono (Icc_subset_Icc_right hx.2.le)) (show 1 ∈ Icc (f 0) (f x) from ⟨start'.le,hit.le⟩)
  have h0 : 0 < c := hc.1.lt_of_ne (by intro h; rw [h,hc'] at start'; exact start'.false)
  have hcL := hc.2.trans_lt hx.2
  have cc : c ∈ Icc 0 L := ⟨h0.le,hcL.le⟩
  refine ⟨c,⟨h0,hcL⟩,(div_eq_one_iff_eq (ha c cc).ne').mp hc',?_,?_⟩
  · intro t ht he
    apply mono.injOn ht cc
    exact ((div_eq_one_iff_eq (ha t ht).ne').mpr he).trans hc'.symm
  · have hleft : StrictAntiOn G (Icc 0 c) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 c) (cg.mono (Icc_subset_Icc_right hcL.le))
      rw [interior_Icc]
      intro t ht
      have mem : t ∈ Ioo 0 L := ⟨ht.1,ht.2.trans hcL⟩
      have hh := Ioo_subset_Icc_self mem
      rw [(d t mem).deriv]
      exact sub_neg.mpr ((div_lt_one (ha t hh)).mp ((mono hh cc ht.2).trans_eq hc'))
    have hright : StrictMonoOn G (Icc c L) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc c L) (cg.mono (Icc_subset_Icc_left h0.le))
      rw [interior_Icc]
      intro t ht
      have mem : t ∈ Ioo 0 L := ⟨h0.trans ht.1,ht.2⟩
      have hh := Ioo_subset_Icc_self mem
      rw [(d t mem).deriv]
      exact sub_pos.mpr ((one_lt_div (ha t hh)).mp (hc'.symm.trans_lt (mono cc hh ht.1)))
    intro t ht ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact hleft ⟨ht.1,h.le⟩ (right_mem_Icc.mpr h0.le) h
    · exact hright (left_mem_Icc.mpr hcL.le) ⟨h.le,ht.2⟩ h

end Spectral.Step
