import Spectral.Pole

/-! Rigidity in the free-trace problem on the whole line.
For finite exponents we use the variable twice the integral of the
modulus of the profile. The matching condition supplies a common
constant in the two flux equations. -/
noncomputable section
open Filter Set Topology Real Spectral.Pole
namespace Spectral.FullProfile

def force (c H ζ t u : ℝ) :=
  c*((t+H)*u^(ζ-1)-u^(-ζ-1))

theorem strict_force {c H ζ δ r t u : ℝ} (hc : 0 < c) (hz : 0 < ζ)
    (hd : 0 < δ) (hr : 1 < r) (ht : 0 < t) (hu : 0 < u) :
    r^(ζ-1)*force c H ζ (t/r^δ) u < force c H ζ t (r*u) := by
  have rp := zero_lt_one.trans hr
  have a : t/r^δ < t := div_lt_self ht (Real.one_lt_rpow hr hd)
  have b : r^(-ζ-1) < r^(ζ-1) :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  unfold force
  rw [Real.mul_rpow rp.le hu.le, Real.mul_rpow rp.le hu.le, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ hc
  linarith only [mul_lt_mul_of_pos_right a (by positivity : 0 < r^(ζ-1)*u^(ζ-1)),
    mul_lt_mul_of_pos_right b (by positivity : 0 < u^(-ζ-1))]

theorem slope_scale {r e ζ δ : ℝ} (hr : 0 < r) (he : 1 < e)
    (rel : δ = 1-ζ/e) (p : ℝ) :
    flux e (r/r^δ*p) = (r^(ζ-1)*r^δ)*flux e p := by
  have ep := zero_lt_one.trans he
  have a : 0 < r/r^δ := by positivity
  unfold flux
  rw [abs_mul, abs_of_pos a, Real.mul_rpow a.le (abs_nonneg p)]
  have b : (r/r^δ)^(e-2)*(r/r^δ) = r^(ζ-1)*r^δ := by
    have s : r/r^δ = r^(1-δ) := by rw [Real.rpow_sub hr, Real.rpow_one]
    rw [← Real.rpow_add_one a.ne', s, ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    congr 1
    rw [rel]
    field_simp
    ring
  rw [← b]
  ring

/-- We give the endpoint hypotheses on the functions of x = t^(1/δ)
used in the comparison. At infinity the use of t = 2r fixes the factor
in the equivalent to one. -/
structure Arc (e c H ζ δ d C : ℝ) (u p : ℝ → ℝ) : Prop where
  positive : ∀ t, 0 < t → 0 < u t
  slope : ∀ t, 0 < t → HasDerivAt u (p t) t
  equation : ∀ t, 0 < t → HasDerivAt (flux e ∘ p) (force c H ζ t (u t)) t
  origin : Tendsto (fun x : ℝ => u (x^δ)/x^d) (𝓝[>] 0) (𝓝 C)
  tail : Tendsto (fun x : ℝ => u (x^δ)/x^(-d)) atTop (𝓝 1)

variable {e c H ζ δ d C : ℝ} {u p v q : ℝ → ℝ}

theorem tangent (U : Arc e c H ζ δ d C u p) (V : Arc e c H ζ δ d C v q)
    (he : 1 < e) (hc : 0 < c) (hz : 0 < ζ) (hδ : 0 < δ) (rel : δ = 1-ζ/e)
    {r t : ℝ} (hr : 1 < r) (ht : 0 < t)
    (above : ∀ᶠ y in 𝓝 t, 0 ≤ r*u (y/r^δ)-v y) :
    r*u (t/r^δ)-v t ≠ 0 := by
  have rp := zero_lt_one.trans hr
  have rs : 0 < r^δ := by positivity
  have df (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun s => r*u (s/r^δ)) (r/r^δ*p (x/r^δ)) x := by
    have h := ((U.slope _ (div_pos hx rs)).comp x
      ((hasDerivAt_id' x).div_const (r^δ))).const_mul r
    convert h using 1
    ring
  have dg : HasDerivAt (flux e ∘ (fun x => r/r^δ*p (x/r^δ)))
      (r^(ζ-1)*force c H ζ (t/r^δ) (u (t/r^δ))) t := by
    have h := ((U.equation _ (div_pos ht rs)).comp (h := fun x : ℝ => x/r^δ) t
      ((hasDerivAt_id' t).div_const (r^δ))).const_mul (r^(ζ-1)*r^δ)
    convert h using 1
    · funext x
      exact slope_scale rp he rel _
    field_simp
  intro eq
  have less := strict_force (H := H) hc hz hδ hr ht (U.positive _ (div_pos ht rs))
  rw [sub_eq_zero.mp eq] at less
  apply no_touch ht (flux_increasing he) df V.slope dg (V.equation _ ht)
    less _ (sub_eq_zero.mp eq)
  exact above.mono (fun _ hy => sub_nonneg.mp hy)

theorem inverse_scale {t : ℝ} (hp : 0 < t) (hδ : 0 < δ) :
    (t^δ)^δ⁻¹ = t ∧ (t^δ⁻¹)^δ = t := by
  rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, mul_inv_cancel₀ hδ.ne',
    inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  exact ⟨rfl,rfl⟩

theorem compare (U : Arc e c H ζ δ d C u p) (V : Arc e c H ζ δ d C v q)
    (he : 1 < e) (hc : 0 < c) (hz : 0 < ζ) (hδ : 0 < δ) (rel : δ = 1-ζ/e)
    (hd : 0 < d) (hd' : d < 1) (hC : 0 < C) :
    ∀ t, 0 < t → v t ≤ u t := by
  have z : ∀ t : ℝ, 0 < t → 0 < t^δ := fun _ ht => Real.rpow_pos_of_pos ht _
  have inc : ∀ x : ℝ, 0 < x → v (x^δ) ≤ u (x^δ) := by
    refine compare_general (u := fun x : ℝ => u (x^δ)) (v := fun x : ℝ => v (x^δ))
      hd' (by linarith : -d < 1) hC (fun t ht => U.positive _ (z t ht)) ?_ ?_
      U.origin V.origin U.tail V.tail ?_
    · intro t ht
      exact (U.slope _ (z t ht)).continuousAt.comp
        (f := fun x : ℝ => x^δ) (continuousAt_id.rpow_const (Or.inl ht.ne'))
    · intro t ht
      exact (V.slope _ (z t ht)).continuousAt.comp
        (f := fun x : ℝ => x^δ) (continuousAt_id.rpow_const (Or.inl ht.ne'))
    intro r t hr ht above
    have rp := zero_lt_one.trans hr
    change r*u ((t/r)^δ) - v (t^δ) ≠ 0
    rw [Real.div_rpow ht.le rp.le]
    apply tangent U V he hc hz hδ rel hr (z t ht)
    have rev : Tendsto (fun x : ℝ => x^δ⁻¹) (𝓝 (t^δ)) (𝓝 t) := by
      have ct : ContinuousAt (fun x : ℝ => x^δ⁻¹) (t^δ) :=
        continuousAt_id.rpow_const (Or.inl (z t ht).ne')
      simpa only [(inverse_scale ht hδ).1] using ct.tendsto
    filter_upwards [rev.eventually above,lt_mem_nhds (z t ht)] with y hy yp
    change 0 ≤ r*u ((y^δ⁻¹/r)^δ) - v ((y^δ⁻¹)^δ) at hy
    rwa [Real.div_rpow (Real.rpow_pos_of_pos yp _).le rp.le, (inverse_scale yp hδ).2] at hy
  intro t ht
  simpa only [(inverse_scale ht hδ).2] using inc (t^δ⁻¹) (Real.rpow_pos_of_pos ht _)

theorem unique (U : Arc e c H ζ δ d C u p) (V : Arc e c H ζ δ d C v q)
    (he : 1 < e) (hc : 0 < c) (hz : 0 < ζ) (hδ : 0 < δ) (rel : δ = 1-ζ/e)
    (hd : 0 < d) (hd' : d < 1) (hC : 0 < C) : EqOn u v (Ioi 0) :=
  fun t ht => le_antisymm (compare V U he hc hz hδ rel hd hd' hC t ht)
    (compare U V he hc hz hδ rel hd hd' hC t ht)

/-- For the sup norm the residual integral can be reduced to a
single factor with varying sign. -/
theorem integral_factor {q z : ℝ} (hq : 1 < q) (hz : 0 < z) :
    -z^2+2*(q*z+1/(q*z)^3)*z+1/z^2-((q*z)^2+3/(q*z)^2) =
      (q-1)^2/z^2*((q+2)/q^3-z^4) := by
  have qp := zero_lt_one.trans hq
  field_simp
  ring

theorem cap_switch {q z : ℝ} (hq : 1 < q) (hz : 0 < z)
    (stationary : -z^2+2*(q*z+1/(q*z)^3)*z+1/z^2-((q*z)^2+3/(q*z)^2) = 0) :
    (q*z)^4 = q*(q+2) := by
  have qp := zero_lt_one.trans hq
  rw [integral_factor hq hz] at stationary
  have h := (mul_eq_zero.mp stationary).resolve_left
    (ne_of_gt (by have : 0 < q-1 := sub_pos.mpr hq; positivity))
  field_simp at h
  linarith only [congrArg (q * ·) h]

def energy (q : ℝ) := -((1-1/q)*(5*q+3)/√(1+2/q))

theorem cap_energy {q b : ℝ} (hq : 1 < q) (hb : 0 < b) (switch : b^4 = q*(q+2)) :
    b^2+3/b^2-6*(q/b)^2 = energy q := by
  have qp := zero_lt_one.trans hq
  have aux : √(1+2/q) = b^2/q := by
    have eq : 1+2/q = (b^2/q)^2 := by
      field_simp
      linarith only [switch]
    rw [eq, Real.sqrt_sq (by positivity)]
  unfold energy
  rw [aux]
  field_simp
  linarith only [switch]

theorem cap_negative {q : ℝ} (hq : 1 < q) : energy q < 0 := by
  have qp := zero_lt_one.trans hq
  have less : 0 < 1-1/q := sub_pos.mpr (div_lt_self zero_lt_one hq)
  unfold energy
  exact neg_neg_of_pos (by positivity)

theorem cap_strict : StrictAntiOn energy (Ioi 1) := by
  intro x hx y hy h
  change 1 < x at hx
  change 1 < y at hy
  have xp := zero_lt_one.trans hx
  have yp := zero_lt_one.trans hy
  have a : 0 < 1-1/x := sub_pos.mpr (div_lt_self zero_lt_one hx)
  have b : 1-1/x < 1-1/y := sub_lt_sub_left (one_div_lt_one_div_of_lt xp h) 1
  have num : (1-1/x)*(5*x+3) < (1-1/y)*(5*y+3) :=
    (mul_lt_mul_of_pos_left (show 5*x+3 < 5*y+3 by linarith) a).trans
      (mul_lt_mul_of_pos_right b (by positivity))
  have den : √(1+2/y) ≤ √(1+2/x) :=
    Real.sqrt_le_sqrt (by
      have h' : 2/y ≤ 2/x := div_le_div_of_nonneg_left (by norm_num) xp h.le
      linarith only [h'])
  unfold energy
  apply neg_lt_neg
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) den)
    (div_lt_div_of_pos_right num (by positivity))

/-- The common energy determines both shifts. -/
theorem matched {q w b t D : ℝ}
    (hq : 1 < q) (hw : 1 < w) (hb : 0 < b) (ht : 0 < t)
    (sb : b^4 = q*(q+2)) (st : t^4 = w*(w+2))
    (matchH : b^2+3/b^2-6*(q/b)^2 = t^2+3/t^2-6*(w/t)^2)
    (left : D = b+1/b^3-2*(q/b)^3) (right : -D = t+1/t^3-2*(w/t)^3) :
    D = 0 := by
  rw [cap_energy hq hb sb,cap_energy hw ht st] at matchH
  have h := cap_strict.injOn (show q ∈ Ioi (1:ℝ) from hq)
    (show w ∈ Ioi (1:ℝ) from hw) matchH
  subst w
  have eq := sb.trans st.symm
  have same : b = t := le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ht.le eq.le)
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hb.le eq.ge)
  subst t
  linarith only [left,right]

end Spectral.FullProfile
