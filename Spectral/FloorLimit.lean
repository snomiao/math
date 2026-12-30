import Spectral.WeightFloor

/-! Endpoint comparison in the positive-floor large-budget limit.
The crossing is proved for all strictly ordered positive free wave
numbers, independently of the interval computation at finite budget. -/
noncomputable section
open Real Set
namespace Spectral.FloorLimit

theorem tanh_strict : StrictMono tanh := by
  intro a b hab
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (cosh_pos a) (cosh_pos b)]
  have h := sinh_pos_iff.mpr (sub_pos.mpr hab)
  rw [sinh_sub] at h
  linarith

theorem positive {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  simpa using tanh_strict hx

theorem sum_formula (x y : ℝ) :
    tanh x+tanh y = tanh (x+y)*(1+tanh x*tanh y) := by
  have a := cosh_pos x
  have b := cosh_pos y
  have d := cosh_pos (x+y)
  simp only [tanh_eq_sinh_div_cosh]
  field_simp
  rw [sinh_add,cosh_add]

def balance (L x a : ℝ) :=
  (a^2+L^2)*tanh (a*x)*tanh (a*(1-x))

theorem balance_mono {L x : ℝ} (hx : 0 < x) (h₁ : x < 1) :
    StrictMonoOn (balance L x) (Ioi 0) := by
  intro a ha b hb hab
  have hp := sub_pos.mpr h₁
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have h := positive (mul_pos ha' hx)
  have h' := positive (mul_pos hb' hx)
  have last := positive (mul_pos ha' hp)
  unfold balance
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul (show a^2+L^2 ≤ b^2+L^2 by gcongr)
      (tanh_strict.monotone (mul_le_mul_of_nonneg_right hab.le hx.le)) h.le (by positivity))
    (tanh_strict (mul_lt_mul_of_pos_right hab hp)) last.le (by positivity)

/-- Unique transition as the background varies. -/
theorem unique_crossing {T L x : ℝ} (hl : 0 < L) (ht : L < T)
    (hx : 0 < x) (h₁ : x < 1) :
    ∃! a : ℝ, 0 < a ∧
       tanh (a*x)*tanh (a*(1-x))=(T^2-L^2)/(a^2+L^2) := by
  have hgap : 0 < T^2-L^2 := by nlinarith only [hl,ht]
  let p := tanh x * tanh (1-x)
  have hp : 0 < p := mul_pos (positive hx) (positive (sub_pos.mpr h₁))
  let r := (T^2-L^2)/p
  have hr : 0 < r := div_pos hgap hp
  let b := 1+r
  have hb : 1 < b := by unfold b; linarith
  have h₀ : 0 < b := by linarith
  have h : r ≤ b^2+L^2 := by unfold b; nlinarith only [hr,sq_nonneg L,sq_nonneg r]
  have hlow : T^2-L^2 ≤ balance L x b := by
    have he : r*p=T^2-L^2 := div_mul_cancel₀ _ hp.ne'
    have h₁' : x ≤ b*x := le_mul_of_one_le_left hx.le hb.le
    have h₂' : 1-x ≤ b*(1-x) := le_mul_of_one_le_left (sub_nonneg.mpr h₁.le) hb.le
    have htanh : p ≤ tanh (b*x)*tanh (b*(1-x)) :=
      mul_le_mul (tanh_strict.monotone h₁') (tanh_strict.monotone h₂')
        (positive (sub_pos.mpr h₁)).le (positive (mul_pos h₀ hx)).le
    unfold balance
    rw [mul_assoc]
    exact he ▸ mul_le_mul h htanh hp.le (by positivity)
  have hcont : Continuous tanh := by
    simp_rw [show tanh = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne'
  have hf : Continuous (balance L x) := by
    unfold balance
    exact ((continuous_id.pow 2 |>.add continuous_const).mul
      (hcont.comp (continuous_id.mul continuous_const))).mul
      (hcont.comp (continuous_id.mul continuous_const))
  have hz : balance L x 0=0 := by simp [balance]
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc h₀.le hf.continuousOn
    (show T^2-L^2 ∈ Icc (balance L x 0) (balance L x b) from
      ⟨by rw [hz]; exact hgap.le,hlow⟩)
  have ha' : 0 < a := lt_of_le_of_ne ha.1 (by
    intro e
    rw [← e,hz] at ea
    exact hgap.ne ea)
  have convert_eq (t : ℝ) : tanh (t*x)*tanh (t*(1-x))=(T^2-L^2)/(t^2+L^2) ↔
      balance L x t=T^2-L^2 := by
    rw [eq_div_iff (show 0 < t^2+L^2 by positivity).ne']
    unfold balance
    ring_nf
  refine ⟨a,⟨ha',(convert_eq a).mpr ea⟩,?_⟩
  rintro b ⟨hb',eb⟩
  exact (balance_mono hx h₁).injOn hb' ha' (((convert_eq b).mp eb).trans ea.symm)

/-- Strict endpoint selection for the ratio of a strictly convex
numerator and a positive concave denominator, in chord form. -/
theorem ends {A B a b C d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hA : 0 < A)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (num : C < (1-t)*A+t*B) (den : (1-t)*a+t*b ≤ d) :
    C/d < max (A/a) (B/b) := by
  let k := max (A/a) (B/b)
  have h₁ : A ≤ k*a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have h₂ : B ≤ k*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have hk : 0 ≤ k := le_trans (div_pos hA ha).le (le_max_left _ _)
  change C/d < k
  rw [div_lt_iff₀ hd]
  linarith only [num,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left h₂ ht,mul_le_mul_of_nonneg_left den hk]


def denom (a x : ℝ) := a*(tanh (a*x)+tanh (a*(1-x)))

theorem denominator_link (a x : ℝ) :
    denom a x = denom a 0*(1+tanh (a*x)*tanh (a*(1-x))) := by
  unfold denom
  rw [sum_formula (a*x) (a*(1-x)),show a*x+a*(1-x)=a by ring]
  simp [mul_assoc]

/-- The endpoint wins against the node exactly on one side
of the scalar crossing. -/
theorem endpoint_selection {T L a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) (h₁ : x < 1) :
    (a^2+T^2)/denom a x < (a^2+L^2)/denom a 0 ↔
      T^2-L^2 < balance L x a := by
  have hd : 0 < denom a 0 := by
    simpa [denom] using mul_pos ha (positive ha)
  have hb : 0 < denom a x :=
    mul_pos ha (add_pos (positive (mul_pos ha hx)) (positive (mul_pos ha (sub_pos.mpr h₁))))
  rw [div_lt_div_iff₀ hb hd,denominator_link a x]
  conv_lhs =>
    rhs
    rw [← mul_assoc, mul_right_comm]
  rw [mul_lt_mul_iff_left₀ hd]
  unfold balance
  constructor <;> intro h <;> linarith only [h]

theorem at_tie {T L A D a e f C : ℝ} (hA : 0 < A) (hD : 0 < D)
    (h₁ : (T^2-L^2)/A*(tanh a/(2*a)) < f-e)
    (h₂ : 2*L^2/A < (T^2-L^2)*(tanh a/(2*a)))
    (h₃ : A/D*f ≤ C) :
    A/D*e+2*L^2/(A*D) < C := by
  have hx : 2*L^2/A < A*(f-e) := by
    apply h₂.trans
    have h := mul_lt_mul_of_pos_left h₁ hA
    rwa [← mul_assoc,mul_div_cancel₀ _ hA.ne'] at h
  apply lt_of_lt_of_le _ h₃
  rw [div_lt_iff₀ hA] at hx
  field_simp
  linarith only [hx]

end Spectral.FloorLimit
