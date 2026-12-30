import Spectral.Crossing
import Spectral.Calibration

/-! Derivative comparisons in the half-interval problem. The integral
hypotheses allow a discontinuous representative of the density.
The variational argument producing the two profiles and the spectral
identification of their reflections are separate analytic inputs. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Spectral.Half

/-- At differentiability points the weight cancels, including on
intervals where the projection would have made the upper mode flat. -/
theorem cancel (a T W m p : ℝ) :
    (a^2-T*W-m*max m 0)-T*(a^2-W-p^2) =
      -(T-1)*a^2-m*max m 0+T*p^2 := by ring

/-- The continuous derivative obtained by cancellation forces a
strict logarithmic slope comparison all the way up to the peak.
Use the differentiable extension of the difference at the right end. -/
theorem projected {L a T : ℝ} {m p R : ℝ → ℝ}
    (ha : 0 < a) (ht : 1 < T)
    (hp : ∀ x ∈ Ioc 0 L, 0 ≤ p x) (finish : R L = 0)
    (defn : ∀ x ∈ Ioc 0 L, R x = m x-T*p x)
    (diff : ∀ x ∈ Ioc 0 L, HasDerivAt R
      (-(T-1)*a^2-m x*max (m x) 0+T*(p x)^2) x) :
    ∀ x ∈ Ioo 0 L, T*p x < m x ∧ 0 < m x := by
  have htp : 0 < T := by linarith
  intro x hx
  have mem : Icc x L ⊆ Ioc 0 L := fun _ h => ⟨hx.1.trans_le h.1,h.2⟩
  have c : ContinuousOn R (Icc x L) := fun z hz =>
    (diff z (mem hz)).continuousAt.continuousWithinAt
  have pos : 0 < R x := by
    by_contra! bad
    refine Crossing.no_return hx.2 c.neg (neg_nonneg.mpr bad) (by simp [finish]) ?_
    intro z hz he
    have h := mem hz
    have zero : m z = T*p z := by
      change -R z = 0 at he
      rw [defn z h] at he
      exact sub_eq_zero.mp (neg_eq_zero.mp he)
    have d := (diff z h).neg.deriv
    change deriv (fun s => -R s) z = _ at d
    rw [d,zero,max_eq_left (mul_nonneg htp.le (hp z h))]
    have h1 := sub_pos.mpr ht
    have strict : 0 < (T-1)*(a^2+T*(p z)^2) := by positivity
    linarith only [strict]
  rw [defn x (mem (left_mem_Icc.mpr hx.2.le))] at pos
  exact ⟨sub_pos.mp pos, lt_of_le_of_lt
    (mul_nonneg htp.le (hp x ⟨hx.1,hx.2.le⟩)) (sub_pos.mp pos)⟩

/-- A nonpositive difference with a positive left boundary value
has an interior minimum, possibly tied with the right endpoint.
Choose the first point of minimum to handle weak order on the graph. -/
theorem first_minimum {L : ℝ} {d : ℝ → ℝ}
    (cont : ContinuousOn d (Icc 0 L)) (right : 0 ≤ d L)
    {t : ℝ} (ht : t ∈ Ioo 0 L) (hd : d t ≤ 0) (hs : d t < d 0) :
    ∃ x ∈ Ioo 0 L, d x ≤ d t ∧ IsMinOn d (Icc 0 L) x ∧
      ∀ y ∈ Icc 0 L, y < x → d x < d y := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht'⟩ cont
  have closed := cont.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := d m))
  obtain ⟨x,hx⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isLeast
    ⟨m,hm,le_refl (d m)⟩
  obtain ⟨mem,bound⟩ := hx.1
  change d x ≤ d m at bound
  have hv := bound.trans (hmin ht')
  have xl : 0 < x := mem.1.lt_of_ne (by
    intro e
    exact hs.not_ge (by simpa only [← e] using hv))
  have xr : x < L := mem.2.lt_of_ne (by
    intro e
    have eq : d t ≤ d m := by
      rw [e] at bound
      exact hd.trans (right.trans bound)
    exact ht.2.not_ge (e.ge.trans (hx.2 ⟨ht',eq⟩)))
  refine ⟨x,⟨xl,xr⟩,hv,fun _ h => bound.trans (hmin h),?_⟩
  intro y hy yx
  exact lt_of_not_ge fun le => yx.not_ge (hx.2 ⟨hy,le.trans bound⟩)

/-- On a neighborhood with a decreasing sign factor, an integral
cannot have an interior minimum strictly below every earlier value.
Only the sign of the second factor is used. -/
theorem no_minimum {l x r : ℝ} {d f z : ℝ → ℝ}
    (hl : l < x) (hr : x < r) (left : d x < d l) (right : d x ≤ d r)
    (anti : AntitoneOn z (Icc l r))
    (sign : ∀ t ∈ Icc l r, (0 ≤ z t → 0 ≤ f t) ∧ (z t < 0 → f t < 0))
    (integrable : IntervalIntegrable f volume x r)
    (lower : (∫ t in l..x, f t) = d x-d l)
    (upper : (∫ t in x..r, f t) = d r-d x) : False := by
  have mid := show x ∈ Icc l r from ⟨hl.le,hr.le⟩
  rcases le_or_gt 0 (z x) with h|h
  · have ge : 0 ≤ ∫ t in l..x, f t := by
      apply intervalIntegral.integral_nonneg hl.le
      intro t ht
      have sub := Icc_subset_Icc_right hr.le ht
      exact (sign t sub).1 (h.trans (anti sub mid ht.2))
    linarith only [lower,left,ge]
  · have lt : 0 < ∫ t in x..r, -f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on integrable.neg ?_ hr
      intro t ht
      have sub : t ∈ Icc l r := ⟨(hl.trans ht.1).le,ht.2.le⟩
      exact neg_pos.mpr ((sign t sub).2 ((anti mid sub ht.1.le).trans_lt h))
    rw [intervalIntegral.integral_neg,upper] at lt
    linarith only [right,lt]


/-- An integrated equation with a local antitone sign test rules
out any nonpositive point below the left endpoint value. -/
theorem local_test {L : ℝ} {d f z : ℝ → ℝ}
    (cont : ContinuousOn d (Icc 0 L)) (right : 0 ≤ d L)
    (integ : ∀ l r, 0 < l → l < r → r < L →
      IntervalIntegrable f volume l r ∧ (∫ t in l..r, f t) = d r-d l)
    (factor : ∀ x ∈ Ioo 0 L, d x ≤ 0 → d x < d 0 →
      ∃ l r, x ∈ Ioo l r ∧ Icc l r ⊆ Ioo 0 L ∧ AntitoneOn z (Icc l r) ∧
        ∀ t ∈ Icc l r, (0 ≤ z t → 0 ≤ f t) ∧ (z t < 0 → f t < 0))
    {t : ℝ} (ht : t ∈ Ioo 0 L) (hs : d t < d 0) : 0 < d t := by
  by_contra! hd
  obtain ⟨x,hx,he,hm,hl⟩ := first_minimum cont right ht hd hs
  obtain ⟨l,r,h,sub,order,sign⟩ := factor x hx (he.trans hd) (he.trans_lt hs)
  have le := h.1.trans h.2
  have li := sub (left_mem_Icc.mpr le.le)
  have ri := sub (right_mem_Icc.mpr le.le)
  exact no_minimum h.1 h.2 (hl l (Ioo_subset_Icc_self li) h.1)
    (hm (Ioo_subset_Icc_self ri)) order sign (integ x r hx.1 h.2 ri.2).1
    (integ l x li.1 h.1 hx.2).2 (integ x r hx.1 h.2 ri.2).2

/-- A closed neighborhood inside any open neighborhood of a point. -/
private theorem near {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ l r, x ∈ Ioo l r ∧ Icc l r ⊆ s := by
  obtain ⟨a,b,h,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨l,al,lx⟩ := exists_between h.1
  obtain ⟨r,xr,rb⟩ := exists_between h.2
  exact ⟨l,r,⟨lx,xr⟩,fun _ h => sub ⟨al.trans_le h.1,h.2.trans_lt rb⟩⟩

/-- The ground derivative cannot be negative. The assumptions
use F' > 0 wherever u' < 0 and the ordered graph at distinct heights.
W is the scaled weight α w. -/
theorem ground {L a : ℝ} {u d F W : ℝ → ℝ}
    (cont : ContinuousOn d (Icc 0 L)) (left : d 0 = 0) (right : d L = 0)
    (pos : ∀ x ∈ Ioo 0 L, 0 < u x)
    (integ : ∀ l r, 0 < l → l < r → r < L →
      IntervalIntegrable (fun t => (a^2-W t)*u t) volume l r ∧
        (∫ t in l..r, (a^2-W t)*u t) = d r-d l)
    (cf : ContinuousOn F (Ioo 0 L))
    (df : ∀ x ∈ Ioo 0 L, d x < 0 → 0 < deriv F x)
    (graph : ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 L, F x < F y → W x ≤ W y) :
    ∀ t ∈ Ioo 0 L, 0 ≤ d t := by
  intro t ht
  by_contra! bad
  have hs := bad.trans_eq left.symm
  apply bad.not_ge
  apply le_of_lt
  apply local_test (z := fun t => a^2-W t) cont right.ge integ _ ht hs
  intro x hx _ lt
  have cd := cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h : {s | s ∈ Ioo 0 L ∧ d s < 0} ∈ 𝓝 x :=
    inter_mem (Ioo_mem_nhds hx.1 hx.2) (cd.eventually (eventually_lt_nhds (lt.trans_eq left)))
  obtain ⟨l,r,hx',sub⟩ := near h
  have sub' : Icc l r ⊆ Ioo 0 L := fun _ m => (sub m).1
  have inc : StrictMonoOn F (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r) (cf.mono sub')
    intro y hy
    exact df y (sub (interior_subset hy)).1 (sub (interior_subset hy)).2
  refine ⟨l,r,hx',sub',?_,?_⟩
  · intro i hi j hj ij
    rcases ij.eq_or_lt with e|lt
    · rw [e]
    · exact sub_le_sub_left (graph i (sub' hi) j (sub' hj) (inc hi hj lt)) _
  · intro s hs'
    have hp := pos s (sub' hs')
    exact ⟨fun le => mul_nonneg le hp.le,fun lt => mul_neg_of_neg_of_pos lt hp⟩


/-- Strict monotonicity of y/u follows from the projected slope. -/
theorem growing {L T : ℝ} {u y du dy : ℝ → ℝ}
    (ht : 1 < T) (hu : ∀ x ∈ Ioo 0 L, 0 < u x) (hy : ∀ x ∈ Ioo 0 L, 0 < y x)
    (pu : ∀ x ∈ Ioo 0 L, 0 ≤ du x)
    (hu' : ∀ x ∈ Ioo 0 L, HasDerivAt u (du x) x)
    (hy' : ∀ x ∈ Ioo 0 L, HasDerivAt y (dy x) x)
    (proj : ∀ x ∈ Ioo 0 L, T*y x*du x < u x*dy x) :
    StrictMonoOn (fun x => y x / u x) (Ioo 0 L) := by
  have der : ∀ x ∈ Ioo 0 L, HasDerivAt (fun t => y t/u t)
      ((dy x*u x-y x*du x)/u x^2) x :=
    fun x h => (hy' x h).div (hu' x h) (hu x h).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 L)
    (fun x h => (der x h).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x h
  rw [(der x h).deriv]
  have p := mul_nonneg (hy x h).le (pu x h)
  apply div_pos _ (sq_pos_of_pos (hu x h))
  linarith only [proj x h,mul_le_mul_of_nonneg_right ht.le p]

/-- At a putative nonpositive point for y'-u', the graph variable
is strictly decreasing and the prefactor u-Ty is positive. -/
theorem descent {T y u v d : ℝ} (ht : 1 < T) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hd : v ≤ d) (h : T*y*d < u*v) :
    T*y < u ∧ 2*T*y*v-2*u*d < 0 := by
  have Tpos : 0 < T := by linarith
  have comp : T*y < u :=
    lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hd (mul_pos Tpos hy).le).trans_lt h) hv.le
  exact ⟨comp,by linarith only [mul_lt_mul_of_pos_right comp hv,
    mul_le_mul_of_nonneg_left hd hu.le]⟩

theorem increasing_term {T u y U Y : ℝ} (ht : 1 < T)
    (hu : 0 < u) (hU : 0 < U) (hx : T*y < u) (hz : T*Y < U)
    (h : y/u < Y/U) : (u-y)/(u-T*y) < (U-Y)/(U-T*Y) := by
  have p := sub_pos.mpr ((div_lt_div_iff₀ hu hU).mp h)
  apply (div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hz)).mpr
  linarith only [mul_pos (sub_pos.mpr ht) p]

theorem differential (T u y a W : ℝ) (h : T*y < u) :
    (a^2-T*W)*y-(a^2-W)*u = (u-T*y)*(W-a^2*((u-y)/(u-T*y))) := by
  have pos := sub_pos.mpr h
  field_simp
  ring


/-- Strict derivative comparison, including at possible jump
points of W. Here d = y' - u', F = T y² - u². The final hypothesis
is precisely the local integrated second-order equation. -/
theorem slope {L a T : ℝ} {u y du dy W F : ℝ → ℝ}
    (ht : 1 < T) (hu : ∀ x ∈ Ioo 0 L, 0 < u x) (hy : ∀ x ∈ Ioo 0 L, 0 < y x)
    (pv : ∀ x ∈ Ioo 0 L, 0 < dy x)
    (cd : ContinuousOn (fun x => dy x-du x) (Icc 0 L))
    (left : du 0 < dy 0) (right : du L = dy L)
    (proj : ∀ x ∈ Ioo 0 L, T*y x*du x < u x*dy x)
    (inc : StrictMonoOn (fun t => y t/u t) (Ioo 0 L))
    (cu : ContinuousOn u (Ioo 0 L)) (cy : ContinuousOn y (Ioo 0 L))
    (cf : ContinuousOn F (Ioo 0 L)) (cdf : ContinuousOn (deriv F) (Ioo 0 L))
    (df : ∀ x ∈ Ioo 0 L, deriv F x = 2*T*y x*dy x-2*u x*du x)
    (graph : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 L, F x < F t → W x ≤ W t)
    (integ : ∀ l r, 0 < l → l < r → r < L →
      IntervalIntegrable (fun t => (a^2-T*W t)*y t-(a^2-W t)*u t) volume l r ∧
      (∫ t in l..r, (a^2-T*W t)*y t-(a^2-W t)*u t) =
        (dy r-du r)-(dy l-du l)) :
    ∀ x ∈ Ioo 0 L, du x < dy x := by
  intro t ht'
  apply sub_pos.mp
  by_contra! bad
  have hs := bad.trans_lt (sub_pos.mpr left)
  apply bad.not_gt
  apply local_test (z := fun x => W x-a^2*((u x-y x)/(u x-T*y x)))
    cd (sub_nonneg.mpr right.le) integ _ ht' hs
  intro x hx h _
  have desc := descent ht (hy x hx) (hu x hx) (pv x hx) (sub_nonpos.mp h) (proj x hx)
  have inhood := Ioo_mem_nhds hx.1 hx.2
  have cty : ContinuousAt (fun t => T*y t) x :=
    continuousAt_const.mul (cy.continuousAt inhood)
  have reg : {s | s ∈ Ioo 0 L ∧ T*y s < u s ∧ deriv F s < 0} ∈ 𝓝 x :=
    inter_mem inhood (inter_mem
      (cty.eventually_lt (cu.continuousAt inhood) desc.1)
      ((cdf.continuousAt inhood).eventually (eventually_lt_nhds
        (show deriv F x < 0 by rw [df x hx]; exact desc.2))))
  obtain ⟨l,r,hx',sub⟩ := near reg
  have sub' : Icc l r ⊆ Ioo 0 L := fun _ m => (sub m).1
  have dec : StrictAntiOn F (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r) (cf.mono sub')
    exact fun _ h => (sub (interior_subset h)).2.2
  refine ⟨l,r,hx',sub',?_,?_⟩
  · intro i hi j hj ij
    rcases ij.eq_or_lt with e|lt
    · rw [e]
    · have hq := increasing_term ht (hu _ (sub' hi)) (hu _ (sub' hj))
        (sub hi).2.1 (sub hj).2.1 (inc (sub' hi) (sub' hj) lt)
      exact sub_le_sub (graph _ (sub' hj) _ (sub' hi) (dec hi hj lt))
        (mul_le_mul_of_nonneg_left hq.le (sq_nonneg a))
  · intro s m
    have p := (sub m).2.1
    dsimp only
    rw [differential T (u s) (y s) a (W s) p]
    exact ⟨fun le => mul_nonneg (sub_nonneg.mpr p.le) le,
      fun lt => mul_neg_of_pos_of_neg (sub_pos.mpr p) lt⟩

/-- If the upper nodal test reaches the calibrated cost,
the duality and ground tests must also be equalities. -/
theorem equality {cost other X Y P H G J peak : ℝ}
    (budget : other ≤ cost) (dual : X-Y-P ≤ other)
    (upper : H ≤ X) (lower : Y ≤ G)
    (passage : peak ≤ H-G+J-P) (sharp : peak-J = cost) :
    H = X ∧ Y = G ∧ X-Y-P = other ∧ other = cost ∧ peak = H-G+J-P := by
  constructor
  · linarith only [budget,dual,upper,lower,passage,sharp]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [budget,dual,upper,lower,passage,sharp]

end Spectral.Half
