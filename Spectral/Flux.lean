import Mathlib.MeasureTheory.Integral.Prod

/-! Local comparison on an interval. We use the integral of the
squared slope against an atomless measure to allow the singular
L² comparison profile. Neither differentiability nor boundedness
of that profile is assumed. -/
noncomputable section
open MeasureTheory Set
namespace Spectral.Flux

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NoAtoms μ] {p q : ℝ → ℝ}

def prim (μ : Measure ℝ) (p : ℝ → ℝ) (x : ℝ) := ∫ y in Iic x, p y ∂μ

theorem parts (hp : Integrable p μ) (hq : Integrable q μ) :
    Integrable (fun x => p x * prim μ q x) μ ∧
    (∫ x, p x * prim μ q x ∂μ) + (∫ x, q x * prim μ p x ∂μ) =
        (∫ x, p x ∂μ)*(∫ x, q x ∂μ) := by
  let S := {z : ℝ × ℝ | z.2 ≤ z.1}
  have hs : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let f := S.indicator (fun z : ℝ × ℝ => p z.1*q z.2)
  have hi : Integrable f (μ.prod μ) := (hp.mul_prod hq).indicator hs
  have a (x) : (∫ y, f (x,y) ∂μ) = p x * prim μ q x := by
    have v : (fun y => f (x,y)) = (Iic x).indicator (fun y => p x*q y) := by
      funext y
      simp [f,S,Set.indicator]
    rw [v, integral_indicator measurableSet_Iic, integral_const_mul]
    rfl
  have b (y) : (∫ x, f (x,y) ∂μ) = ((∫ x, p x ∂μ) - prim μ p y)*q y := by
    have v : (fun x => f (x,y)) = (Ici y).indicator (fun x => p x*q y) := by
      funext x
      simp [f,S,Set.indicator]
    have eq := integral_add_compl (μ := μ) (measurableSet_Iio (a:=y)) hp
    rw [compl_Iio, ← integral_Iic_eq_integral_Iio] at eq
    rw [v, integral_indicator measurableSet_Ici, integral_mul_const, ← eq]
    simp [prim]
  have eq : (∫ x, ∫ y, f (x,y) ∂μ ∂μ) = ∫ y, ∫ x, f (x,y) ∂μ ∂μ :=
    integral_integral_swap (f := fun x y => f (x,y)) hi
  have hi' := hi.integral_prod_left
  simp_rw [a] at hi' eq
  refine ⟨hi',?_⟩
  have v (y) : (∫ x, f (x,y) ∂μ) =
      (∫ x, p x ∂μ)*q y - q y*prim μ p y := by rw [b]; ring
  have hj := hi.integral_prod_right
  simp_rw [v] at eq hj
  have hq' : Integrable (fun y => q y * prim μ p y) μ := by
    have w := (hq.const_mul (∫ x, p x ∂μ)).sub hj
    simpa only [Pi.sub_def,sub_sub_cancel] using w
  rw [eq, integral_sub (hq.const_mul _) hq',integral_const_mul,sub_add_cancel]

theorem squared (hp : Integrable p μ) :
    2*(∫ x, p x * prim μ p x ∂μ) = (∫ x, p x ∂μ)^2 := by
  simpa only [two_mul, pow_two] using (parts hp hp).2

theorem prim_squared (hp : Integrable p μ) (x : ℝ) :
    2*prim μ (fun y => p y * prim μ p y) x = (prim μ p x)^2 := by
  have h := squared (μ := μ.restrict (Iic x)) (p := p) hp.integrableOn
  have eq : prim μ (fun y => p y * prim μ p y) x =
      ∫ y in Iic x, p y * prim (μ.restrict (Iic x)) p y ∂μ := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    have sub : Iic y ⊆ Iic x := Iic_subset_Iic.mpr hy
    dsimp [prim]
    rw [Measure.restrict_restrict measurableSet_Iic,inter_eq_left.mpr sub]
  rw [eq]
  exact h

theorem cubic (hp : Integrable p μ) :
    Integrable (fun x => p x * (prim μ p x)^2) μ ∧
    3*(∫ x, p x*(prim μ p x)^2 ∂μ) = (∫ x, p x ∂μ)^3 := by
  let q := fun x => p x*prim μ p x
  have hq : Integrable q μ := (parts hp hp).1
  have hh := parts hq hp
  have eq : (fun x => p x * (prim μ p x)^2) = fun x => q x * prim μ p x := by
    funext x
    dsimp [q]
    ring
  have aux : (fun x => p x * prim μ q x) =
      fun x => (1/2:ℝ) * (q x * prim μ p x) := by
    funext x
    dsimp [q]
    linarith only [congrArg (p x * ·) (prim_squared hp x)]
  have e := hh.2
  rw [aux,integral_const_mul] at e
  rw [eq]
  refine ⟨hh.1,?_⟩
  have h : 2*(∫ x, q x ∂μ) = (∫ x, p x ∂μ)^2 := squared hp
  linarith only [e,congrArg (· * (∫ x, p x ∂μ)) h]

def field (μ : Measure ℝ) (p : ℝ → ℝ) (B L x : ℝ) :=
  L-B*prim μ (fun x => p x^2) x

theorem moment (hp : Integrable (fun x => p x^2) μ) (B L : ℝ) :
    Integrable (fun x => (p x * field μ p B L x)^2) μ ∧
    3*B*(∫ x, (p x * field μ p B L x)^2 ∂μ) =
      L^3 - (L - B*(∫ x, p x^2 ∂μ))^3 := by
  let f := fun x => p x^2
  have a : Integrable f μ := hp
  have b := (parts a a).1
  have c := (cubic a).1
  have eq : (fun x => (p x * field μ p B L x)^2) =
      (fun x => L^2*f x - (2*L*B)*(f x*prim μ f x) + B^2*(f x*(prim μ f x)^2)) := by
    funext x
    dsimp [field, f]
    ring
  rw [eq]
  have int := (a.const_mul (L^2)).sub (b.const_mul (2*L*B))
  simp only [Pi.sub_def] at int
  refine ⟨int.add (c.const_mul _),?_⟩
  rw [integral_add int (c.const_mul _),integral_sub (a.const_mul _) (b.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  change 3*B*(L^2*(∫ x, f x ∂μ)-(2*L*B)*(∫ x, f x * prim μ f x ∂μ) +
    B^2*(∫ x, f x * (prim μ f x)^2 ∂μ)) = L^3-(L-B*(∫ x, f x ∂μ))^3
  linarith only [congrArg (· * (L*B^2)) (squared a),
    congrArg (· * B^3) (cubic a).2]

/-- The mean-square comparison depends only on the endpoint
values. In particular it is unchanged by replacing p with q. -/
theorem same_moment (hp : Integrable (fun x => p x^2) μ)
    (hq : Integrable (fun x => q x^2) μ)
    (same : (∫ x, p x^2 ∂μ) = ∫ x, q x^2 ∂μ) {B : ℝ} (hb : 0 < B) (L : ℝ) :
    (∫ x, (p x * field μ p B L x)^2 ∂μ) =
      ∫ x, (q x * field μ q B L x)^2 ∂μ := by
  apply mul_left_cancel₀ (show 3*B ≠ 0 by positivity)
  rw [(moment hp B L).2,(moment hq B L).2,same]

/-- Integrate the limiting local variation. The primitive of the
difference of the two squared slopes vanishes at both ends. -/
theorem patch (hp : Integrable p μ) (hq : Integrable q μ)
    (hp2 : Integrable (fun x => p x^2) μ) (hq2 : Integrable (fun x => q x^2) μ)
    (same : (∫ x, p x^2 ∂μ) = ∫ x, q x^2 ∂μ) (B L : ℝ) :
    (∫ x, -2*(q x-p x)*field μ p B L x -
        2*B*prim μ q x*(q x^2-p x^2) ∂μ) =
      2*(∫ x, p x*field μ p B L x - q x*field μ q B L x ∂μ) := by
  let Δ := fun x => q x^2-p x^2
  have hΔ : Integrable Δ μ := hq2.sub hp2
  have zero : (∫ x, Δ x ∂μ) = 0 := by
    unfold Δ
    rw [integral_sub hq2 hp2,same,sub_self]
  have first := parts hq hΔ
  have second := parts hΔ hq
  have sumzero := first.2
  rw [zero,mul_zero] at sumzero
  have hf {u : ℝ → ℝ} (hu : Integrable u μ) (hu2 : Integrable (fun x => u x^2) μ) :
      Integrable (fun x => u x*field μ u B L x) μ := by
    have v : (fun x => u x*field μ u B L x) =
        fun x => L*u x - B*(u x*prim μ (fun x => u x^2) x) := by
      funext x
      unfold field
      ring
    rw [v]
    exact (hu.const_mul _).sub ((parts hu hu2).1.const_mul _)
  have hi := (hf hp hp2).sub (hf hq hq2)
  have aux (x) : prim μ Δ x =
      prim μ (fun y => q y^2) x - prim μ (fun y => p y^2) x := by
    unfold prim Δ
    rw [integral_sub hq2.integrableOn hp2.integrableOn]
  have eq : (fun x => -2*(q x-p x)*field μ p B L x - 2*B*prim μ q x*(q x^2-p x^2)) =
      fun x => 2*(p x*field μ p B L x-q x*field μ q B L x) -
        2*B*(q x*prim μ Δ x+Δ x*prim μ q x) := by
    funext x
    rw [aux]
    unfold field Δ
    ring
  have both := first.1.add second.1
  simp only [Pi.add_def] at both
  simp only [Pi.sub_def] at hi
  rw [eq,integral_sub (hi.const_mul _) (both.const_mul _),
    integral_const_mul,integral_const_mul,integral_add first.1 second.1,
    sumzero,mul_zero,sub_zero]

omit [NoAtoms μ]

theorem slack_identity {f : ℝ → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) {A : ℝ}
    (rms : (∫ x, f x ^ 2 ∂μ) = μ.real univ * A^2) (C : ℝ) :
    (∫ x, (f x-C)^2 ∂μ) =
      2*C*(μ.real univ * A - (∫ x, f x ∂μ)) + μ.real univ * (A-C)^2 := by
  have eq : (fun x => (f x-C)^2) = fun x => f x^2-2*C*f x+C^2 := by
    funext x
    ring
  have h := hs.sub (hf.const_mul (2*C))
  simp only [Pi.sub_def] at h
  rw [eq,integral_add h (integrable_const _),integral_sub hs (hf.const_mul _),
    integral_const_mul,integral_const,rms,smul_eq_mul]
  ring

theorem rms_bound {f : ℝ → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) {A : ℝ} (ha : 0 < A)
    (rms : (∫ x, f x ^ 2 ∂μ) = μ.real univ * A^2) :
    (∫ x, f x ∂μ) ≤ μ.real univ * A := by
  have h : 0 ≤ ∫ x, (f x-A)^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  rw [slack_identity hf hs rms A,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

/-- When the initial product is constant, the change equals exactly
the slack of the new profile. -/
theorem recovery {f : ℝ → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) {C : ℝ} (hc : 0 < C)
    (equal : (∫ x, f x ^ 2 ∂μ) = μ.real univ * C^2) :
    2*(∫ x, C-f x ∂μ) = (∫ x, (f x-C)^2 ∂μ)/C := by
  rw [integral_sub (integrable_const _) hf,integral_const,smul_eq_mul,
    slack_identity hf hs equal C,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  field_simp

end Spectral.Flux
