import Spectral.Pruefer

/-! Angular variation on the negative arc. The cut is fixed in the
spatial integrations below. The two scalar derivatives of R can be
different on the two open arcs, so no derivative at the cut is needed. -/

noncomputable section
namespace Spectral.Virial
open MeasureTheory Set
variable {a b l L : ℝ} {R D V W : ℝ → ℝ}

def flux (R D : ℝ → ℝ) (x : ℝ) := x*((R x)^2-(D x)^2)+R x*D x

theorem identity (hab : a ≤ b) (cr : ContinuousOn R (Icc a b))
    (cd : ContinuousOn D (Icc a b)) (cv : ContinuousOn V (Icc a b))
    (hr : ∀ x ∈ Ioo a b, HasDerivAt R (D x) x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt D ((1+V x)*R x) x) :
    (∫ x in a..b, 2*(R x)^2) +
    (∫ x in a..b, V x*((R x)^2-2*x*R x*D x)) = flux R D b-flux R D a := by
  have hf : ContinuousOn (flux R D) (Icc a b) :=
    (continuousOn_id.mul ((cr.pow 2).sub (cd.pow 2))).add (cr.mul cd)
  have h₁ : IntervalIntegrable (fun x => 2*(R x)^2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (continuousOn_const.mul (cr.pow 2))
  have h₂ : IntervalIntegrable (fun x => V x*((R x)^2-2*x*R x*D x)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (cv.mul ((cr.pow 2).sub
      (((continuousOn_const.mul continuousOn_id).mul cr).mul cd)))
  rw [← intervalIntegral.integral_add h₁ h₂]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf ?_ (h₁.add h₂)
  intro x hx
  have r := hr x hx
  have d := hd x hx
  have h := ((hasDerivAt_id' x).mul ((r.pow 2).sub (d.pow 2))).add (r.mul d)
  apply HasDerivAt.hasDerivWithinAt
  unfold flux
  convert h using 1
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem two_arcs (hl : 0 ≤ l) (hL : l ≤ L) (cr : ContinuousOn R (Icc 0 L))
    (cd : ContinuousOn D (Icc 0 L)) (cv : ContinuousOn V (Icc 0 l))
    (hr : ∀ x ∈ Ioo 0 L, HasDerivAt R (D x) x)
    (hd : ∀ x ∈ Ioo 0 l, HasDerivAt D ((1+V x)*R x) x)
    (hf : ∀ x ∈ Ioo l L, HasDerivAt D (R x) x)
    (h₀ : R 0 = 1) (h₁ : R L = 0) :
    (∫ x in 0..l, V x*((R x)^2-2*x*R x*D x)) =
    -D 0 - (2*(∫ x in 0..L, (R x)^2)+L*(D L)^2) := by
  have cs := Icc_subset_Icc_right (a := (0:ℝ)) hL
  have ct := Icc_subset_Icc_left (b := L) hl
  have first := identity hl (cr.mono cs) (cd.mono cs) cv (fun x hx =>
    hr x ⟨hx.1,hx.2.trans_le hL⟩) hd
  have last := identity (V := fun _ => 0) hL (cr.mono ct) (cd.mono ct)
    continuousOn_const (fun x hx => hr x ⟨hl.trans_lt hx.1,hx.2⟩)
    (fun x hx => by simpa using hf x hx)
  simp only [flux,h₀,h₁,zero_mul,intervalIntegral.integral_zero, intervalIntegral.integral_const_mul]
    at first last
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl ((cr.mono cs).pow 2))
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hL ((cr.mono ct).pow 2))
  linarith only [first,last,h₃]

/-- Integration by parts at a moving endpoint. Subtracting R(l)^2
before integrating removes the boundary term, even if V(l) is nonzero. -/
theorem cut (hl : 0 ≤ l) (cr : ContinuousOn R (Icc 0 l))
    (cd : ContinuousOn D (Icc 0 l)) (cv : ContinuousOn V (Icc 0 l))
    (cw : ContinuousOn W (Icc 0 l))
    (hr : ∀ x ∈ Ioo 0 l, HasDerivAt R (D x) x)
    (hv : ∀ x ∈ Ioo 0 l, HasDerivAt V (W x) x) :
    (∫ x in 0..l, (2*V x+x*W x)*((R x)^2-(R l)^2)) =
    (∫ x in 0..l, V x*((R x)^2-2*x*R x*D x))-(∫ x in 0..l, V x)*(R l)^2 := by
  let f := fun x => x*V x*((R x)^2-(R l)^2)
  have hf : ContinuousOn f (Icc 0 l) :=
    (continuousOn_id.mul cv).mul ((cr.pow 2).sub continuousOn_const)
  have h₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl
    (show ContinuousOn (fun x => (2*V x+x*W x)*((R x)^2-(R l)^2)) (Icc 0 l) from
      ((continuousOn_const.mul cv).add (continuousOn_id.mul cw)).mul
        ((cr.pow 2).sub continuousOn_const))
  have h₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl
    (show ContinuousOn (fun x => V x*((R x)^2-2*x*R x*D x)) (Icc 0 l) from
      cv.mul ((cr.pow 2).sub (((continuousOn_const.mul continuousOn_id).mul cr).mul cd)))
  have h₃ := (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl cv).mul_const ((R l)^2)
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub h₂ h₃,
    ← sub_eq_zero, ← intervalIntegral.integral_sub h₁ (h₂.sub h₃)]
  refine Eq.trans ?_ (show f l-f 0 = 0 by simp [f])
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hl hf ?_ (h₁.sub (h₂.sub h₃))
  intro x hx
  have h := ((hasDerivAt_id' x).mul (hv x hx)).mul (((hr x hx).pow 2).sub_const ((R l)^2))
  apply HasDerivAt.hasDerivWithinAt
  convert h using 1
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

theorem pointwise {x r d c : ℝ} (hr : 0 ≤ r) (hc : -x*d ≤ 1-r) :
    r^2-2*x*r*d ≤ 1 ∧ -2*x*r*d-r^2-c^2 ≤ 1/3 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc hr,sq_nonneg (r-1)]
  · linarith only [mul_le_mul_of_nonneg_left hc hr,sq_nonneg (3*r-1),sq_nonneg c]

theorem integrated (hl : 0 ≤ l) (cr : ContinuousOn R (Icc 0 l))
    (cd : ContinuousOn D (Icc 0 l)) (cv : ContinuousOn V (Icc 0 l))
    (hv : ∀ x ∈ Icc 0 l, 0 ≤ V x)
    (hr : ∀ x ∈ Icc 0 l, 0 ≤ R x)
    (hc : ∀ x ∈ Icc 0 l, -x*D x ≤ 1-R x) :
    (∫ x in 0..l, V x*((R x)^2-2*x*R x*D x)) ≤ (∫ x in 0..l, V x) ∧
    (∫ x in 0..l, V x*(-2*x*R x*D x-(R x)^2-(R l)^2)) ≤ (∫ x in 0..l, V x)/3 := by
  have hv₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl cv
  constructor
  · apply intervalIntegral.integral_mono_on hl _ hv₁
    · intro x hx
      simpa using mul_le_mul_of_nonneg_left (pointwise (c := R l) (hr x hx)
        (hc x hx)).1 (hv x hx)
    · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl (cv.mul ((cr.pow 2).sub
        (((continuousOn_const.mul continuousOn_id).mul cr).mul cd)))
  · rw [div_eq_mul_one_div, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hl _ (hv₁.mul_const _)
    · intro x hx
      exact mul_le_mul_of_nonneg_left (pointwise (c := R l) (hr x hx) (hc x hx)).2 (hv x hx)
    · exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hl (cv.mul
       (((((continuousOn_const.mul continuousOn_id).mul cr).mul cd).sub
          (cr.pow 2)).sub continuousOn_const))

end Spectral.Virial
