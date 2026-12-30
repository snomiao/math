import Spectral.Pruefer

/-! Error bounds for the forward optimization on a grid.
The inverse gap extends to the origin of the closed cone x ≥ T y.
In particular the estimates do not presume a positive last level. -/
noncomputable section
namespace Spectral.ForwardBounds

variable {x y u v T d M e : ℝ}

def inverseGap (x y : ℝ) := x*y/(x-y)

private lemma cone_factor (hT : 1 < T) (hy : 0 ≤ y) (hc : T*y ≤ x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/(T-1) ∧ t*x = (1+t)*y ∧ inverseGap x y = t*x := by
  have hd := sub_pos.mpr hT
  rcases hy.eq_or_lt with hz | hp
  · subst y
    exact ⟨0,le_rfl,by positivity,by simp,by simp [inverseGap]⟩
  have hs : 0 < x-y := sub_pos.mpr ((lt_mul_of_one_lt_left hp hT).trans_le hc)
  refine ⟨y/(x-y),by positivity,?_,?_,?_⟩
  · exact (div_le_div_iff₀ hs hd).mpr (by linarith)
  · field_simp
    ring
  · unfold inverseGap
    ring

/-- A Lipschitz bound in reciprocal coordinates, valid even for two
zero levels. -/
theorem gap_cone (hT : 1 < T) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hc : T*y ≤ x) (hc' : T*v ≤ u) (hx : |x-u| ≤ e) (hy' : |y-v| ≤ e) :
    |inverseGap x y - inverseGap u v| ≤ (T^2+1)/(T-1)^2 * e := by
  obtain ⟨t,ht,hbt,et,bt⟩ := cone_factor hT hy hc
  obtain ⟨s,hs,hbs,es,bs⟩ := cone_factor hT hv hc'
  have hd := sub_pos.mpr hT
  have he := (abs_nonneg _).trans hx
  have eq : inverseGap x y - inverseGap u v =
      (1+t)*(1+s)*(y-v)-t*s*(x-u) := by
    rw [bt,bs]
    linarith only [et,es,congrArg (fun q => s*q) et,congrArg (fun q => t*q) es]
  rw [eq]
  calc
    _ ≤ |(1+t)*(1+s)*(y-v)| + |t*s*(x-u)| := abs_sub _ _
    _ = (1+t)*(1+s)*|y-v| + t*s*|x-u| := by
      rw [abs_mul, abs_mul (t*s), abs_of_nonneg (by positivity : 0 ≤ (1+t)*(1+s)),
        abs_of_nonneg (mul_nonneg ht hs)]
    _ ≤ (1+1/(T-1))*(1+1/(T-1))*e + 1/(T-1)*(1/(T-1))*e := by
      gcongr
    _ = _ := by field_simp; ring

private theorem fraction (hd : 0 < d) (hx : d ≤ x) (hu : d ≤ u)
    (hv : 0 ≤ v) (hm : v/u ≤ M) (h₁ : |x-u| ≤ e) (h₂ : |y-v| ≤ e) :
    |y/x - v/u| ≤ (1+M)/d * e := by
  have xp := hd.trans_le hx
  have up := hd.trans_le hu
  have hp := div_nonneg hv up.le
  have hM := hp.trans hm
  have he := (abs_nonneg _).trans h₁
  rw [show y/x - v/u = ((y-v)-v/u*(x-u))/x by field_simp; ring,
    abs_div,abs_of_pos xp]
  calc
    _ ≤ (|y-v| + |v/u*(x-u)|)/x := div_le_div_of_nonneg_right (abs_sub _ _) xp.le
    _ = (|y-v| + v/u*|x-u|)/x := by rw [abs_mul,abs_of_nonneg hp]
    _ ≤ (e + M*e)/d := by gcongr
    _ = _ := by ring

theorem inverse_ratio (hd : 0 < d) (hx : d ≤ x) (hu : d ≤ u)
    (hv : 0 ≤ v) (hm : v ≤ u) (h₁ : |x-u| ≤ e) (h₂ : |y-v| ≤ e) :
    |y/x - v/u| ≤ 2/d * e := by
  have h := fraction hd hx hu hv ((div_le_one (hd.trans_le hu)).mpr hm) h₁ h₂
  simpa [one_add_one_eq_two] using h

theorem ratio (hd : 0 < d) (hy : d ≤ y) (hv : d ≤ v)
    (hu : 0 ≤ u) (hm : u ≤ M) (h₁ : |x-u| ≤ e) (h₂ : |y-v| ≤ e) :
    |x/y - u/v| ≤ (1/d + M/d^2) * e := by
  have hM := hu.trans hm
  have he : u/v ≤ M/d := by gcongr
  convert fraction hd hy hv hu he h₂ h₁ using 1
  field_simp

private lemma inverse (hd : 0 < d) (hx : d ≤ x) (hu : d ≤ u)
    (h : |x-u| ≤ e) : |1/x-1/u| ≤ e/d^2 := by
  have xp := hd.trans_le hx
  have up := hd.trans_le hu
  have he := (abs_nonneg _).trans h
  rw [show 1/x-1/u = (u-x)/(x*u) by field_simp,abs_div,
    abs_of_pos (mul_pos xp up),abs_sub_comm u x,sq]
  gcongr

theorem gap (hd : 0 < d) (hy : d ≤ y) (hv : d ≤ v)
    (hx : y ≤ x) (hu : v ≤ u) (h₁ : |x-u| ≤ e) (h₂ : |y-v| ≤ e) :
    |(1/y-1/x) - (1/v-1/u)| ≤ 2/d^2 * e := by
  rw [show (1/y-1/x) - (1/v-1/u) = (1/y-1/v)-(1/x-1/u) by ring]
  calc
    _ ≤ |1/y-1/v| + |1/x-1/u| := abs_sub _ _
    _ ≤ e/d^2 + e/d^2 := add_le_add (inverse hd hy hv h₂)
      (inverse hd (hy.trans hx) (hv.trans hu) h₁)
    _ = _ := by ring

end Spectral.ForwardBounds
