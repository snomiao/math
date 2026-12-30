import Spectral.Step
import Spectral.Pruefer

/-! The gap at a sup norm cap. The cumulative estimate below uses
a nonnegative logarithmic derivative and its integrated upper bound.
The spectral equations, Wirtinger estimate, angular inputs and finite
interval enumerations are separate from this module. -/
noncomputable section
open MeasureTheory Set Real
namespace Spectral.CapPhase

/-- Integration of the first integral, using the two level
equations and the contact value -1. -/
theorem virial {S R V W A T z s d P M N D : ℝ}
    (low : S+z*V=A*M) (high : R+z*W=T*A*N)
    (ground : z = A*s+P) (support : D=T*N-M+s)
    (first : R-S-z*(W-V)+A*D=d+z) :
    2*(R-S) = d+P := by
  linarith only [low,high,ground,first,congrArg (A * ·) support]

/-- An elementary estimate for the cumulative square of p. Here V
is its primitive. The pointwise input follows from p' ≤ K and p ≥ 0. -/
theorem cumulative {p V : ℝ → ℝ} {x K : ℝ} (hx : 0 ≤ x)
    (cp : Continuous p) (cv : Continuous V) (h0 : V 0 = 0)
    (hd : ∀ t ∈ Icc 0 x, HasDerivAt V (p t) t)
    (hp : ∀ t ∈ Icc 0 x, 0 ≤ p t)
    (bound : ∀ t ∈ Icc 0 x, p t^2 ≤ 2*K*V t) :
    (∫ t in 0..x, p t^2)^2 ≤ K*(V x)^3 := by
  let Q := ∫ t in 0..x, p t^2
  have nonneg : 0 ≤ Q :=
    intervalIntegral.integral_nonneg hx (fun t _ => sq_nonneg (p t))
  have v : 0 ≤ V x := by
    have d : ∀ t ∈ uIcc 0 x, HasDerivAt V (p t) t := by
      rw [uIcc_of_le hx]
      exact hd
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (cp.intervalIntegrable 0 x)
    rw [h0,sub_zero] at e
    exact e ▸ intervalIntegral.integral_nonneg hx hp
  have aux (a : ℝ) : 2*a*Q ≤ a^2*V x+K*(V x)^2 := by
    let g := fun t => (a^2+2*K*V t)*p t
    have cg : Continuous g := by unfold g; fun_prop
    have deriv : ∀ t ∈ uIcc 0 x, HasDerivAt (fun r => a^2*V r+K*(V r)^2) (g t) t := by
      rw [uIcc_of_le hx]
      intro t ht
      convert ((hd t ht).const_mul (a^2)).add (((hd t ht).pow 2).const_mul K) using 1
      unfold g
      ring
    have le : ∀ t ∈ Icc 0 x, 2*a*p t^2 ≤ g t := by
      intro t ht
      unfold g
      linarith only [mul_nonneg (sq_nonneg (a-p t)) (hp t ht),
        mul_le_mul_of_nonneg_right (bound t ht) (hp t ht)]
    have h := intervalIntegral.integral_mono_on (μ := volume) hx
      (((cp.pow 2).intervalIntegrable _ _).const_mul (2*a)) (cg.intervalIntegrable 0 x) le
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cg.intervalIntegrable 0 x),
      h0] at h
    simpa [Q] using h
  change Q^2 ≤ _
  rcases v.eq_or_lt with h|h
  · have h' := aux 1
    rw [← h] at h' ⊢
    have q : Q = 0 := by linarith
    simp [q]
  have h' := aux (Q/V x)
  field_simp at h'
  linarith only [h']

theorem linear {K L V P Q : ℝ} (hk : 0 < K) (hp : 0 < P)
    (hv : 0 ≤ V) (hq : 0 ≤ Q) (le : Q ≤ P)
    (hL : K*L^3 ≤ P^2) (hQ : Q^2 ≤ K*V^3) :
    L/P*Q ≤ V := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : 0 ≤ V * P)
  apply le_of_mul_le_mul_left _ hk
  calc
    K*(L*Q)^3 = K*L^3*Q^3 := by ring
    _ ≤ P^2*Q^3 := mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ P^2*(K*V^3*P) := by
      rw [pow_succ Q 2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hQ le hq (by positivity)) (sq_nonneg _)
    _ = K*(V*P)^3 := by ring

/-- A lower bound for the derivative energy of the ground mode,
obtained by integrating a polynomial of the cumulative square.
No assumption that p is strictly positive is required. -/
theorem energy {p V : ℝ → ℝ} {K L : ℝ} (hk : 0 < K) (hl : 0 ≤ L)
    (cp : Continuous p) (cv : Continuous V) (h0 : V 0 = 0)
    (hd : ∀ t ∈ Icc 0 1, HasDerivAt V (p t) t)
    (hp : ∀ t ∈ Icc 0 1, 0 ≤ p t)
    (bound : ∀ t ∈ Icc 0 1, p t^2 ≤ 2*K*V t)
    (pos : 0 < (∫ t in (0:ℝ)..1, p t^2))
    (cube : K*L^3 ≤ (∫ t in (0:ℝ)..1, p t^2)^2) :
    (∫ t in (0:ℝ)..1, p t^2)*(1+L+L^2/3) ≤
      (∫ t in (0:ℝ)..1, (exp (V t)*p t)^2) := by
  let Q := fun x => ∫ t in (0:ℝ)..x, p t^2
  let P := Q 1
  change 0 < P at pos
  let a := L/P
  have dp (x : ℝ) : HasDerivAt Q (p x^2) x :=
    intervalIntegral.integral_hasDerivAt_right ((cp.pow 2).intervalIntegrable _ _)
      ((cp.pow 2).stronglyMeasurableAtFilter _ _) (cp.pow 2).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr (fun x => (dp x).continuousAt)
  have cmp : ∀ x ∈ Icc 0 1, ((1+a*Q x)*p x)^2 ≤ (exp (V x)*p x)^2 := by
    intro x hx
    have inc : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have aux := cumulative hx.1 cp cv h0 (fun t h => hd t (inc h))
      (fun t h => hp t (inc h)) (fun t h => bound t (inc h))
    have hg : 0 ≤ V x := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < 2*K by positivity)
      exact (sq_nonneg _).trans (bound x hx)
    have hQ : 0 ≤ Q x := intervalIntegral.integral_nonneg hx.1
      (fun _ _ => sq_nonneg _)
    have le : Q x ≤ P := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((cp.pow 2).intervalIntegrable _ _)
    have h : a*Q x ≤ V x := linear hk pos hg hQ le cube aux
    have e : 1+a*Q x ≤ exp (V x) := by linarith only [h,add_one_le_exp (V x)]
    have ha : 0 ≤ a := div_nonneg hl pos.le
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (hp x hx))
      (mul_le_mul_of_nonneg_right e (hp x hx)) _
  let g := fun x => ((1+a*Q x)*p x)^2
  have cg : Continuous g := by unfold g; fun_prop
  have ch : Continuous (fun x => (exp (V x)*p x)^2) := by fun_prop
  have d : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun t => Q t+a*Q t^2+(a^2/3)*Q t^3) (g x) x := by
    intro x _
    convert ((dp x).add (((dp x).pow 2).const_mul a)).add
      (((dp x).pow 3).const_mul (a^2/3)) using 1
    unfold g
    ring
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _) cmp
  have q0 : Q 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cg.intervalIntegrable 0 1),q0] at h
  refine le_trans (le_of_eq ?_) h
  change P*(1+L+L^2/3) = P+a*P^2+a^2/3*P^3-(0+a*0^2+a^2/3*0^3)
  unfold a
  field_simp
  ring

/-- The ground mode satisfies this pointwise inequality when
its logarithmic derivative has square integral at most 1/4. -/
theorem ground_point {x : ℝ} (hx : 1 ≤ x) (cap : x ≤ 5/3) :
    (8/5)*x*(x-1) ≤ x^2-1 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr cap)]

theorem ground_integral {u : ℝ → ℝ} {S k : ℝ} (hk : 0 < k)
    (cu : Continuous u) (hu : ∀ x ∈ Icc 0 1, 1 ≤ u x ∧ u x ≤ 5/3)
    (equation : S ≤ k*(∫ x in (0:ℝ)..1, u x*(u x-1))) :
    1+8*S/(5*k) ≤ (∫ x in (0:ℝ)..1, u x^2) := by
  have c : Continuous (fun x => u x*(u x-1)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((c.intervalIntegrable _ _).const_mul (8/5))
    (((cu.pow 2).intervalIntegrable _ _).sub (intervalIntegrable_const (c := (1:ℝ))))
    (fun x hx => by
      simpa only [mul_assoc] using ground_point (hu x hx).1 (hu x hx).2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((cu.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  simp only [sub_zero,one_smul] at h
  field_simp
  linarith only [equation,mul_le_mul_of_nonneg_left h hk.le]

/-- The gap stationarity condition and the Dirichlet--Neumann
Poincaré bound give a lower bound for the initial slope. -/
theorem slope {S R V W z T d P χ F : ℝ} (hc : 0 < χ) (hf : F*χ ≤ 2*T)
    (nonneg : 0 ≤ S+z*V) (stationary : R+z*W = T*(S+z*V))
    (wirtinger : R+z*W ≤ χ*R) (identity : 2*(R-S)=d+P) :
    F*z*V+(F-2)*S-P ≤ d := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right hf nonneg, stationary,
    wirtinger, congrArg (χ * ·) identity]

/-- Validity of the inequality used to discard a rectangle.
Lower-case variables denote certified lower bounds except that
K bounds the ground wave number squared from above. -/
theorem box_bound {S V z T d P F t l p m K A : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hz : 0 < l) (hlz : l ≤ z)
    (hf : 3 ≤ F) (hp : 0 ≤ p) (hP : p ≤ P)
    (hm : 1 ≤ m) (hS : m*P ≤ S) (hK : 0 < K)
    (hV : 1+8*S/(5*K) ≤ V)
    (low : F*z*V+(F-2)*S-P ≤ d) (high : T*d ≤ A+z) :
    t*(F*l*(1+8*(m*p)/(5*K))+(F-2)*(m*p)-p) ≤ A+z := by
  have hf' : 0 < F := by linarith
  have hm' : 0 < m := by linarith
  have hu : m*p ≤ S := (mul_le_mul_of_nonneg_left hP hm'.le).trans hS
  have k : 0 < 5*K := by positivity
  have hv : 1+8*(m*p)/(5*K) ≤ V := by
    refine le_trans ?_ hV
    gcongr
  have g : 1 ≤ (F-2)*m := one_le_mul_of_one_le_of_one_le (by linarith) hm
  have pos : 0 ≤ F*l*(1+8*(m*p)/(5*K))+(F-2)*(m*p)-p := by
    linarith only [mul_le_mul_of_nonneg_right g hp,
      show 0 ≤ F*l*(1+8*(m*p)/(5*K)) by positivity]
  have hz' := hz.trans_le hlz
  have zcmp : F*l*(1+8*(m*p)/(5*K)) ≤ F*z*V := by gcongr
  have cmp : F*l*(1+8*(m*p)/(5*K))+(F-2)*(m*p)-p ≤ d := by
    linarith only [low,zcmp,mul_le_mul_of_nonneg_left hS
      (show 0 ≤ F-2 by linarith),mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr hP)]
  exact (mul_le_mul htT cmp pos (ht.trans_le htT).le).trans high

/-- Converting an angular inequality to a strict ratio bound. -/
theorem angular_test {t T A B s h a R : ℝ} (ht : 0 < t)
    (hs : 0 ≤ s) (cap : s ≤ h)
    (growth : T*A ≥ B) (lower : 0 ≤ A)
    (speed : T ≤ t → 5*R*a ≤ 9*a*a-4*A*h)
    (certificate : 9*a*a*t-4*s*B < 5*R*a*t) : t < T := by
  by_contra! le
  have g : B ≤ t*A := growth.trans (mul_le_mul_of_nonneg_right le lower)
  linarith only [certificate,mul_le_mul_of_nonneg_right (speed le) ht.le,
    mul_le_mul_of_nonneg_left g hs,mul_le_mul_of_nonneg_left cap (mul_nonneg ht.le lower)]

/-- The complementary range z ≤ 1/64. Here y is T times
the square root of z. -/
theorem small_angle {x y : ℝ} (cap : x ≤ 1/8)
    (hy : 0 ≤ y) (h : 1 ≤ y*(x/2+√2)) : 2/3 ≤ y := by
  have r : √2 ≤ 17/12 := by rw [Real.sqrt_le_iff]; norm_num
  have up : x/2+√2 ≤ 3/2 := by linarith
  linarith only [h,mul_le_mul_of_nonneg_left up hy]

theorem small_gap {T z A d : ℝ} (ht : 0 < T)
    (hz : z ≤ 1/64) (lower : 4/9 ≤ T^2*z)
    (slope : (200/101)*T*z ≤ d) (high : T*d ≤ A+z) :
    18/5 < (T-1)*A := by
  have h : 16/3 ≤ T := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ht.le
    linarith only [lower,mul_le_mul_of_nonneg_left hz (sq_nonneg T)]
  have a : (200/101)*(4/9)-1/64 ≤ A := by
    linarith only [hz,high,lower,mul_le_mul_of_nonneg_left slope ht.le]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a),h,a]

/-- Differentiate the matching equation in v and z.
The negative square integral b comes from the hyperbolic side. -/
theorem derivatives {A U v z b : ℝ} (hu : 0 < U)
    (match_v : U*v = 2*A) (match_z : U*z = U+2*b) :
    v = 2*A/U ∧ z = 1+2*b/U := by
  constructor
  · rw [eq_div_iff hu.ne',mul_comm]
    exact match_v
  field_simp
  linarith only [match_z]

/-- Sign of the velocity difference after clearing denominators. -/
theorem derivative_sign {A B U Y v : ℝ} (hu : 0 < U) (hy : 0 < Y)
    (hv : 0 < v) :
    2*A/U < 2*B/Y ↔ 0 < v^2*(B*U-A*Y) := by
  rw [div_lt_div_iff₀ hu hy, mul_pos_iff_of_pos_left (sq_pos_of_pos hv)]
  constructor <;> intro h <;> linarith only [h]

/-- A downward crossing test that stays regular near the corner
of zero background and zero mean. -/
theorem downward {A B U Y p m dU dY R S : ℝ}
    (ha : 0 < A) (hu : 0 < U) (hy : 0 < Y)
    (hp : 0 ≤ p) (hs : 0 ≤ S)
    (u : dU = -2-2*p*U+(2*A/U)*R) (y : dY = -2-2*m*Y+(2*B/Y)*S)
    (eq : B*U = A*Y)
    (test : 4*A/B+2*m*U-4+2*B*R/Y < 0) :
    (2-dY)/Y < (2-dU)/U := by
  have hb : 0 < B := pos_of_mul_pos_left (eq.symm ▸ mul_pos ha hy) hu.le
  have e : A/B=U/Y := by
    rw [div_eq_div_iff hb.ne' hy.ne']
    linarith
  have h : A/U=B/Y := by
    rw [div_eq_div_iff hu.ne' hy.ne']
    linarith
  rw [mul_div_assoc,e] at test
  rw [u,y,mul_div_assoc 2 A U,h,div_lt_div_iff₀ hy hu]
  field_simp at test ⊢
  linarith only [test,mul_lt_mul_of_pos_left test hy,
    mul_nonneg hp (show 0 ≤ U*Y^2 by positivity),
    mul_nonneg hs (show 0 ≤ B*U by positivity)]

end Spectral.CapPhase
