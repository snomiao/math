import Spectral.Pruefer

/-! The quadratures for the upper periodic ratio determine at most one
triple. The change of variable in the angular integral makes each order
comparison pointwise. -/

noncomputable section
namespace Spectral.Cusp
open MeasureTheory Set Real

def lengthDensity (x y t : ℝ) : ℝ := (1-t) / √((x+t)*(1+y-t))

def massDensity (x y t : ℝ) : ℝ := t * √(1+y-t) / ((x+t)*√(x+t))

def bend (L t : ℝ) : ℝ := L*t / (1+L-t)

def factor (x y L : ℝ) : ℝ := √((1+L+y)*(x-L)) / (1+L)

def avg (f : ℝ → ℝ) := 2 * ∫ u in 0..π/2, f (sin u ^ 2)

def angle (x y L : ℝ) := avg (fun t => factor x y L * lengthDensity x y (bend L t))

variable {x y r s L M t : ℝ}

lemma length_cont {f : ℝ → ℝ} (hx : 0 < x) (hy : 0 < y) (cf : Continuous f)
    (hf : ∀ u, f u ∈ Icc (0:ℝ) 1) :
    Continuous (fun u => lengthDensity x y (f u)) := by
  unfold lengthDensity
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  intro u
  have hu := hf u
  exact ne_of_gt (sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2])))

lemma mass_cont (hx : 0 < x) (y : ℝ) :
    Continuous (fun u => massDensity x y (sin u ^ 2)) := by
  unfold massDensity
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  intro u
  positivity

lemma sin_in (u : ℝ) : sin u ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,sin_sq_le_one u⟩

lemma avg_lt {f g : ℝ → ℝ}
    (cf : Continuous (fun u => f (sin u ^ 2))) (cg : Continuous (fun u => g (sin u ^ 2)))
    (cmp : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) (strict : f 0 < g 0 ∨ f 1 < g 1) :
    avg f < avg g := by
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ) < 2)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos cf.continuousOn cg.continuousOn (fun u _ => cmp _ (sin_in u))
  rcases strict with h|h
  · exact ⟨0,left_mem_Icc.mpr pi_div_two_pos.le,by simpa using h⟩
  · exact ⟨π/2,right_mem_Icc.mpr pi_div_two_pos.le,by simpa using h⟩

lemma length_lt (hx : 0 < x) (hy : 0 < y) (hr : x ≤ r) (hs : y ≤ s)
    (hd : x < r ∨ y < s) :
    avg (lengthDensity r s) < avg (lengthDensity x y) := by
  have hrp := hx.trans_le hr
  have hsp := hy.trans_le hs
  apply avg_lt (length_cont (hx.trans_le hr) (hy.trans_le hs) (by fun_prop) sin_in)
    (length_cont hx hy (by fun_prop) sin_in)
  · intro t ht
    have ht' := ht.1
    have hv : 0 < 1+y-t := by linarith [ht.2]
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) (by positivity)
    exact sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) hv.le (by positivity))
  · left
    simp only [lengthDensity, sub_zero, add_zero]
    apply div_lt_div_of_pos_left one_pos (by positivity)
    apply sqrt_lt_sqrt (by positivity)
    rcases hd with h|h
    · exact (mul_lt_mul_of_pos_right h (by positivity : 0 < 1+y)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · exact (mul_lt_mul_of_pos_left (by linarith : 1+y < 1+s) hx).trans_le
        (mul_le_mul_of_nonneg_right hr (by positivity))

lemma mass_lt (hx : 0 < x) (hs : 0 < s) (hr : x < r) (hy : s ≤ y) :
    avg (massDensity r s) < avg (massDensity x y) := by
  apply avg_lt (mass_cont (hx.trans hr) s) (mass_cont hx y)
  · intro t ht
    have ht' := ht.1
    have hz : 0 < x+t := by positivity
    have hc : x+t < r+t := by linarith
    apply div_le_div₀
    · positivity
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) ht'
    · positivity
    · exact mul_le_mul hc.le (sqrt_le_sqrt hc.le) (by positivity) (by linarith)
  · right
    unfold massDensity
    have hc : x+1 < r+1 := by linarith
    have hv : 0 < 1+s-1 := by linarith
    refine lt_of_lt_of_le (div_lt_div_of_pos_left (c := (x+1)*√(x+1)) (by positivity) (by positivity) ?_) ?_
    · exact (mul_lt_mul_of_pos_right hc (by positivity : 0 < √(x+1))).trans_le
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hc.le) (by linarith))
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) one_pos.le) (by positivity)

lemma parameters_unique (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : 0 < s)
    (time : avg (lengthDensity x y) = avg (lengthDensity r s))
    (mass : avg (massDensity x y) = avg (massDensity r s)) : x = r ∧ y = s := by
  have e : x = r := by
    rcases lt_trichotomy x r with h|h|h
    · rcases le_total y s with l|l
      · exact ((length_lt hx hy h.le l (.inl h)).ne time.symm).elim
      · exact ((mass_lt hx hs h l).ne mass.symm).elim
    · exact h
    · rcases le_total s y with l|l
      · exact ((length_lt hr hs h.le l (.inl h)).ne time).elim
      · exact ((mass_lt hr hy h l).ne mass).elim
  subst r
  exact ⟨rfl,le_antisymm
    (le_of_not_gt fun h => (length_lt hx hs le_rfl h.le (.inr h)).ne time)
    (le_of_not_gt fun h => (length_lt hx hy le_rfl h.le (.inr h)).ne time.symm)⟩


lemma bend_in (hL : 0 < L) (ht : t ∈ Icc (0:ℝ) 1) :
    bend L t ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < 1+L-t := by linarith [ht.2]
  have h := ht.1
  exact ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).mpr
    (by linarith [ht.2, mul_le_mul_of_nonneg_left ht.2 hL.le])⟩

lemma bend_le (hL : 0 < L) (hM : L < M) (ht : t ∈ Icc (0:ℝ) 1) :
    bend L t ≤ bend M t := by
  apply (div_le_div_iff₀ (by linarith [ht.2] : 0 < 1+L-t)
    (by linarith [ht.2] : 0 < 1+M-t)).mpr
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hM.le) ht.1) (sub_nonneg.mpr ht.2)]

private lemma decomp (hy : 0 < y) (ht : t ≤ 1) :
    (1-t)/√(1+y-t) = √(1+y-t) - y/√(1+y-t) := by
  have h : 0 < 1+y-t := by linarith
  field_simp
  nlinarith [sq_sqrt h.le]

lemma length_le (hx : 0 < x) (hy : 0 < y) (hr : r ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (le : r ≤ s) : lengthDensity x y s ≤ lengthDensity x y r := by
  have p : 0 < x+s := by linarith [hs.1]
  have q : 0 < x+r := by linarith [hr.1]
  have h : 0 < 1+y-s := by linarith [hs.2]
  have v : √(1+y-s) ≤ √(1+y-r) := sqrt_le_sqrt (by linarith)
  unfold lengthDensity
  rw [sqrt_mul p.le, sqrt_mul q.le, mul_comm √(x+s), mul_comm √(x+r),
      ← div_div, ← div_div]
  apply div_le_div₀
  · exact div_nonneg (sub_nonneg.mpr hr.2) (sqrt_nonneg _)
  · rw [decomp hy hs.2, decomp hy hr.2]
    exact sub_le_sub v (div_le_div_of_nonneg_left hy.le (sqrt_pos.mpr h) v)
  · positivity
  · exact sqrt_le_sqrt (by linarith)

private lemma factor_eq (hy : 0 < y) (hL : 0 < L) (hl : L < x) :
    factor x y L = √((1+y/(1+L))*((x-L)/(1+L))) := by
  have hx : 0 < x-L := sub_pos.mpr hl
  have he : (1+y/(1+L))*((x-L)/(1+L)) = ((1+L+y)*(x-L))/(1+L)^2 := by
    field_simp
  rw [he,sqrt_div (by positivity),sqrt_sq (by positivity)]
  rfl

lemma factor_lt (hy : 0 < y) (hL : 0 < L) (hM : L < M) (hm : M < x) :
    factor x y M < factor x y L := by
  have h : 0 < M := hL.trans hM
  have e : 1+L < 1+M := by linarith
  have f : 0 < x-M := sub_pos.mpr hm
  have lt : (x-M)/(1+M) < (x-L)/(1+L) :=
    div_lt_div₀ (by linarith) e.le (by linarith) (by positivity)
  rw [factor_eq hy h hm, factor_eq hy hL (hM.trans hm)]
  apply sqrt_lt_sqrt (by positivity)
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (add_le_add_left (div_le_div_of_nonneg_left hy.le (by positivity) e.le) 1) lt (by positivity) (by positivity)

lemma angle_cont (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) :
    Continuous (fun u => factor x y L * lengthDensity x y (bend L (sin u ^ 2))) := by
  have c : Continuous (fun u => bend L (sin u ^ 2)) := by
    unfold bend
    refine Continuous.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    intro u
    exact ne_of_gt (by linarith [sin_sq_le_one u])
  exact continuous_const.mul (length_cont hx hy c (fun u => bend_in hL (sin_in u)))

lemma angle_lt (hy : 0 < y) (hL : 0 < L) (hM : L < M) (hm : M < x) :
    angle x y M < angle x y L := by
  have h := hL.trans hM
  have hx := h.trans hm
  have lt := factor_lt hy hL hM hm
  apply avg_lt (angle_cont hx hy h) (angle_cont hx hy hL)
  · intro t ht
    have hl := bend_in hL ht
    have hn := bend_in h ht
    exact mul_le_mul_of_nonneg lt.le (length_le hx hy hl hn (bend_le hL hM ht))
      (div_nonneg (sqrt_nonneg _) (by positivity))
      (div_nonneg (sub_nonneg.mpr hl.2) (sqrt_nonneg _))
  · left
    simp only [bend, mul_zero, zero_div]
    exact mul_lt_mul_of_pos_right lt (by simp only [lengthDensity,sub_zero,add_zero]; positivity)

/-- Injectivity on the physical domain of the three scalar quadratures. -/
theorem unique (hy : 0 < y) (hs : 0 < s) (hL : 0 < L) (hl : L < x)
    (hM : 0 < M) (hm : M < r)
    (time : avg (lengthDensity x y) = avg (lengthDensity r s))
    (mass : avg (massDensity x y) = avg (massDensity r s))
    (phase : angle x y L = angle r s M) : x = r ∧ y = s ∧ L = M := by
  obtain ⟨rfl,rfl⟩ := parameters_unique (hL.trans hl) hy (hM.trans hm) hs time mass
  exact ⟨rfl,rfl,le_antisymm
    (le_of_not_gt fun h => (angle_lt hy hM h hl).ne phase)
    (le_of_not_gt fun h => (angle_lt hy hL h hm).ne phase.symm)⟩

end Spectral.Cusp
