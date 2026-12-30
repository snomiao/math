import Spectral.Wave

/-! Second-order trace test. A pair at the auxiliary level replaces the
trigonometric coordinates. Its Wronskian squared is G² times the square
of the angular speed. All integrals use the original space variable. -/
noncomputable section
open Set MeasureTheory
namespace Spectral.Contrast

variable {a α β z k s : ℝ} {p : Profile}

lemma Mode.cv (U : Mode a z p) : Continuous U.v :=
  continuous_iff_continuousAt.mpr fun x => (U.dv x).continuousAt

lemma product_closed {U V : Mode a z p} (hw : p.w 1 = p.w 0)
    (hs : s^2 = 1) (hu : U.ends s) (hv : V.ends s) :
    (Wave.product U V).closed := by
  unfold Wave.closed
  dsimp only [Wave.product]
  rw [hu.1,hu.2,hv.1,hv.2,hw]
  have e (x y : ℝ) : s*x*(s*y) = x*y := by
    rw [show s*x*(s*y) = s^2*(x*y) by ring,hs,one_mul]
  simp only [e,and_self]

lemma mix_closed {F J : Wave a z p} (hf : F.closed) (hj : J.closed) (b c : ℝ) :
    (F.mix J b c).closed := by
  simp [Wave.closed,Wave.mix,hf.1,hf.2.1,hf.2.2,hj.1,hj.2.1,hj.2.2]

variable (X : Wave a α p) (Y : Wave a β p)
    (U V : Mode a z p)

def realPart := (Wave.product U U).mix (Wave.product V V) 1 (-1)
def imagPart := (Wave.product U V).mix (Wave.product V U) 1 1
def radialSum := (Wave.product U U).mix (Wave.product V V) 1 1
def wronskian (x : ℝ) := U.u x*V.v x-U.v x*V.u x

def density (F : Wave a z p) (x : ℝ) :=
  -F.h x/2 * (β/(β-z)*(F.f x*Y.g x-F.g x*Y.f x)
                    -α/(α-z)*(F.f x*X.g x-F.g x*X.f x))

def pairing (F : Wave a z p) := ∫ x in (0:ℝ)..1, density X Y F x

def fluxTerm (G F : Wave a z p) (x : ℝ) :=
  F.h x*(F.f x*G.g x-F.g x*G.f x)

lemma density_continuous (F : Wave a z p) : Continuous (density X Y F) := by
  unfold density
  have := F.cf
  have := F.cg
  have := F.ch
  have := X.cf
  have := X.cg
  have := Y.cf
  have := Y.cg
  fun_prop

lemma reduce_density (flat : ∀ x, Y.f x-X.f x=k) (hz : z ≠ 0)
    (ha : α ≠ z) (hb : β ≠ z)
    (G F : Wave a z p)
    (rad : ∀ x, G.f x = β*Y.f x-α*X.f x-α*β*k/z) (x : ℝ) :
    density X Y F x = z/(2*((β-z)*(α-z))) * fluxTerm G F x := by
  have first : G.g x = β*Y.g x-α*X.g x := by
    have dr := G.df x
    change HasDerivAt G.f _ x at dr
    rw [funext rad] at dr
    exact dr.unique ((((Y.df x).const_mul β).sub ((X.df x).const_mul α)).sub_const _)
  have da := sub_ne_zero.mpr ha
  have db := sub_ne_zero.mpr hb
  unfold density fluxTerm
  rw [first,rad,← flat x,(flat_jets X Y flat x).1]
  field_simp
  ring

lemma flux_sum_scalar (w v u du y dy : ℝ) :
    (2*w*(2*u*du-2*y*dy)+v*(u^2-y^2)) *
      ((u^2-y^2)*(2*u*du+2*y*dy)-(2*u*du-2*y*dy)*(u^2+y^2)) +
    (2*w*(2*du*y+2*u*dy)+v*(2*u*y)) *
      ((2*u*y)*(2*u*du+2*y*dy)-(2*du*y+2*u*dy)*(u^2+y^2)) =
    -8*(w*(u^2+y^2)*(u*dy-du*y)^2) := by ring

lemma flux_sum (x : ℝ) :
    fluxTerm (radialSum U V) (realPart U V) x +
    fluxTerm (radialSum U V) (imagPart U V) x =
      -8*(p.w x*(radialSum U V).f x*(wronskian U V x)^2) := by
  have e := flux_sum_scalar (p.w x) (p.dw x) (U.u x) (U.v x) (V.u x) (V.v x)
  unfold fluxTerm Wave.h wronskian
  dsimp only [realPart,imagPart,radialSum,Wave.mix,Wave.product]
  convert e using 1 <;> ring

def traceMass := ∫ x in (0:ℝ)..1, p.w x*(radialSum U V).f x*(wronskian U V x)^2

theorem trace_sum (flat : ∀ x, Y.f x-X.f x=k) (hz : z ≠ 0)
    (ha : α ≠ z) (hb : β ≠ z)
    (rad : ∀ x, (radialSum U V).f x = β*Y.f x-α*X.f x-α*β*k/z) :
    pairing X Y (realPart U V) + pairing X Y (imagPart U V) =
      -4*z/((β-z)*(α-z))*traceMass U V := by
  unfold pairing traceMass
  rw [← intervalIntegral.integral_add
    ((density_continuous X Y (realPart U V)).intervalIntegrable _ _)
    ((density_continuous X Y (imagPart U V)).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [reduce_density X Y flat hz ha hb _ _ rad,reduce_density X Y flat hz ha hb _ _ rad,
      ← mul_add,flux_sum,← div_div]
  ring

theorem mass_pos (hw : ∀ x ∈ unit, 0 < p.w x) (hne : wronskian U V 0 ≠ 0) :
    0 < traceMass U V := by
  have c : Continuous (wronskian U V) := (U.cu.mul V.cv).sub (U.cv.mul V.cu)
  have e (x : ℝ) : (radialSum U V).f x = U.u x^2+V.u x^2 := by
    simp [radialSum,Wave.product,Wave.mix,sq]
  have cont := (p.cw.mul (radialSum U V).cf).mul (c.pow 2)
  apply intervalIntegral.integral_pos zero_lt_one cont.continuousOn
  · intro x hx
    exact mul_nonneg (mul_nonneg (hw x ⟨hx.1.le,hx.2⟩).le
      (by rw [e]; positivity)) (sq_nonneg _)
  · have hpos : 0 < (radialSum U V).f 0 := by
      rw [e]
      by_contra! hn
      have hu : U.u 0 = 0 := by nlinarith [sq_nonneg (V.u 0)]
      have hv : V.u 0 = 0 := by nlinarith [sq_nonneg (U.u 0)]
      exact hne (by simp [wronskian,hu,hv])
    exact ⟨0,⟨le_rfl,zero_le_one⟩,mul_pos (mul_pos (hw 0 ⟨le_rfl,zero_le_one⟩) hpos)
      (sq_pos_of_ne_zero hne)⟩

/-- At either auxiliary level one of the two directions has the sign
of β-z. It has zero mean and kills every mixed first variation on both
original eigenspaces. The coefficient is the pairing for one normalized
separator. It is independent of that separator when the auxiliary
profile is fixed, by reduce_density. -/
theorem choose_direction (flat : ∀ x, Y.f x-X.f x=k) (hα : 0 < α)
    (ha : α < z) (hb : β ≠ z) (hw : ∀ x ∈ unit, 0 < p.w x)
    (period : p.w 1 = p.w 0) (hs : s^2 = 1)
    (hu : U.ends s) (hv : V.ends s) (hne : wronskian U V 0 ≠ 0)
    (rad : ∀ x, (radialSum U V).f x = β*Y.f x-α*X.f x-α*β*k/z) :
    ∃ F : Wave a z p, F.closed ∧ (∫ x in (0:ℝ)..1, F.h x) = 0 ∧
      0 < (β-z)*pairing X Y F ∧
      ∀ (t : ℝ), (t = α ∨ t = β) → ∀ (A B : Mode a t p) (σ : ℝ),
        σ^2 = 1 → A.ends σ → B.ends σ →
        (∫ x in (0:ℝ)..1, F.h x * A.u x * B.u x) = 0 := by
  have hz := hα.trans ha
  have pos : 0 < (β-z)*(pairing X Y (realPart U V)+pairing X Y (imagPart U V)) := by
    rw [trace_sum X Y U V flat hz.ne' ha.ne hb rad]
    have e : (β-z)*(-4*z/((β-z)*(α-z))*traceMass U V) =
        (4*z*traceMass U V)/(z-α) := by
      have h₁ := sub_ne_zero.mpr hb
      have h₂ := sub_ne_zero.mpr ha.ne
      rw [show z-α = -(α-z) by ring]
      field_simp
    rw [e]
    exact div_pos (mul_pos (by positivity) (mass_pos U V hw hne)) (sub_pos.mpr ha)
  rw [mul_add] at pos
  have pick : ∃ F : Wave a z p, F.closed ∧ 0 < (β-z)*pairing X Y F := by
    by_cases h : 0 < (β-z)*pairing X Y (realPart U V)
    · exact ⟨_,mix_closed (product_closed period hs hu hu)
        (product_closed period hs hv hv) 1 (-1),h⟩
    · refine ⟨imagPart U V,mix_closed (product_closed period hs hu hv)
        (product_closed period hs hv hu) 1 1,?_⟩
      linarith only [pos,h]
  obtain ⟨F,hc,good⟩ := pick
  refine ⟨F,hc,F.mean_zero hz.ne' hc,good,?_⟩
  intro t ht A B σ hσ hA hB
  have htz : t ≠ z := ht.elim (fun e => e.symm ▸ ha.ne) (fun e => e.symm ▸ hb)
  exact block_zero F A B htz period hc hσ hA hB

/-- The angular deficit for the exceptional Robin problem. -/
theorem robin_deficit {T K J L A v u r : ℝ}
    (hT : 0 < T) (hK : 0 < K) (hL : 0 < L) (hJ : 0 < J)
    (h : L = K-(T-1)*u^2) (e : L*r=u*v)
    (j : J = v^2+A*u^2+T*L*r^2) (q : ℝ) :
    J*(1+T*K/J*q^2) - (v^2+(A+T*(T-1)*q^2)*u^2+2*T*q*u*v) = T*L*(q-r)^2 ∧
    (v^2+(A+T*(T-1)*q^2)*u^2+2*T*q*u*v)/(1+T*K/J*q^2) ≤ J := by
  have hl : T*K-T*(T-1)*u^2 = T*L := by rw [h]; ring
  have hp : T*(T-1)*u^2 ≤ T*K := sub_nonneg.mp (by rw [hl]; exact (mul_pos hT hL).le)
  have stat : (T*K-T*(T-1)*u^2)*r=T*u*v := by rw [hl,mul_assoc,e,mul_assoc]
  have eq : J*(1+T*K/J*q^2) = J+T*K*q^2 := by field_simp
  constructor
  · rw [eq,← hl]
    exact (Angle.exact_bound (H := J) (A := A) (by rw [hl]; exact j) stat hp q).1
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [eq]
    exact (Angle.exact_bound (H := J) (A := A) (by rw [hl]; exact j) stat hp q).2

end Spectral.Contrast
