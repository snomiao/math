import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear response when an interval first acquires mass or a free end appears.
The displacement variables are independent coordinates in the nonnegative orthant.
The full family of responses to the external data belongs to a single convex hull.
The proof releases one coordinate at a time and uses no determinant formula. -/

noncomputable section
namespace Spectral.RobinChange

variable {ι : Type*} [Fintype ι]
variable {E : Type*}

def Positive (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ v, v ≠ 0 → 0 < v ⬝ᵥ H v

theorem rigid {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hp : Positive H)
    {v : ι → ℝ} (hv : ∀ i, v i * H v i ≤ 0) : v = 0 := by
  by_contra h
  exact (hp v h).not_ge (Finset.sum_nonpos fun i _ => hv i)

theorem orthant {x y f g : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hxf : x ⬝ᵥ f = 0) (hyg : y ⬝ᵥ g = 0) :
    (x-y) ⬝ᵥ (f-g) ≤ 0 := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hxf,hyg]
  have a : 0 ≤ x ⬝ᵥ g := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hg i)
  have b : 0 ≤ y ⬝ᵥ f := Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hf i)
  linarith only [a,b]

theorem unique {F : (ι → ℝ) → (ι → ℝ)}
    (h : ∀ x y, x ≠ y → 0 < (x-y) ⬝ᵥ (F x-F y))
    {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ F x) (hg : 0 ≤ F y)
    (hxf : x ⬝ᵥ F x = 0) (hyg : y ⬝ᵥ F y = 0) : x=y := by
  by_contra ne
  exact (h x y ne).not_ge (orthant hx hy hf hg hxf hyg)

/-- The curvature in a direction lies between fixing all coordinates
and allowing them all to vary. -/
theorem sandwich {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hp : Positive H)
    (symm : ∀ x y, x ⬝ᵥ H y = y ⬝ᵥ H x)
    {v z b : ι → ℝ} (free : H v = -b)
    (cone : ∀ i, z i * (H z i + b i) ≤ 0) (a : ℝ) :
    a + v ⬝ᵥ b ≤ a + z ⬝ᵥ b ∧ a + z ⬝ᵥ b ≤ a := by
  have ps : ∀ x, 0 ≤ x ⬝ᵥ H x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    exact (hp x hx).le
  have h : z ⬝ᵥ (H z + b) ≤ 0 := Finset.sum_nonpos fun i _ => cone i
  rw [dotProduct_add] at h
  have hc := ps (z-v)
  rw [map_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,symm v z,free,
    dotProduct_neg,dotProduct_neg] at hc
  constructor <;> linarith only [hc,h,ps z]

section Forms
variable [AddCommGroup E] [Module ℝ E]

/-- Two linear forms with nonpositive product have a common
mixing coefficient, valid in every direction. -/
theorem mixing (f g : E →ₗ[ℝ] ℝ) (h : ∀ d, f d * g d ≤ 0) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ d, (1-t)*f d + t*g d = 0 := by
  by_cases h0 : ∀ x, f x = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun d => by simp [h0 d]⟩
  obtain ⟨x,hx⟩ := not_forall.mp h0
  let u := (f x)⁻¹ • x
  have hu : f u = 1 := by simp [u,hx]
  have hn : g u ≤ 0 := by simpa [hu] using h u
  have hk : ∀ w, f w = 0 → g w = 0 := by
    intro w hw
    by_contra ne
    let c := (1-g u)/g w
    have he : c*g w = 1-g u := div_mul_cancel₀ _ ne
    have hl := h (u+c • w)
    simp only [map_add,map_smul,hu,hw,smul_eq_mul,mul_zero,add_zero,one_mul] at hl
    linarith only [he,hl]
  have hd : 0 < 1-g u := by linarith only [hn]
  refine ⟨1/(1-g u),⟨div_nonneg zero_le_one hd.le,(div_le_one hd).mpr ?_⟩,?_⟩
  · linarith only [hn]
  intro d
  have he := hk (d-f d • u) (by simp [hu])
  simp only [map_sub,map_smul,smul_eq_mul] at he
  field_simp
  linarith only [he]
end Forms

def Mixed (p : ι → ℝ) (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := (1-p i)*v i+p i*H v i
  map_add' v w := by
    ext i
    simp only [map_add,Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem one_row {x y t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-t)*x + t*y = 0) : x*y ≤ 0 := by
  rcases ht.1.eq_or_lt with eq|pos
  · simp [← eq] at h
    simp [h]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero]
  nlinarith only [congrArg (fun a : ℝ => a*x) h,
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg x)]

theorem invertible {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hh : Positive H) :
    Function.Bijective (Mixed p H) := by
  have hi : Function.Injective (Mixed p H) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    exact rigid hh fun i => one_row (hp i) (congrFun h i)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem basis_response {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hh : Positive H) (i : ι) :
    ∃ v, v i = 1 ∧ 0 < H v i ∧ ∀ j, j ≠ i → Mixed p H v j = 0 := by
  classical
  let q := Function.update p i 0
  have hq : ∀ j, q j ∈ Set.Icc (0:ℝ) 1 := by
    intro j
    by_cases he : j = i
    · simp [he,q]
    simpa [q,he] using hp j
  obtain ⟨v,hv⟩ := (invertible hq hh).2 (Pi.single i 1)
  have h1 : v i = 1 := by simpa [Mixed,q] using congrFun hv i
  have hr : ∀ j, j ≠ i → Mixed p H v j = 0 := by
    intro j hj
    simpa [Mixed,q,hj] using congrFun hv j
  refine ⟨v,h1,?_,hr⟩
  by_contra! he
  have hz := rigid hh (v := v) (fun j => by
    by_cases hj : j = i
    · simpa [hj,h1] using he
    exact one_row (hp j) (hr j hj))
  simp [hz] at h1

def Solves (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : ι → ℝ) (b X : E → ι → ℝ) : Prop :=
  ∀ d i, Mixed p H (X d) i + p i * b d i = 0

def extremes (H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (b : E → ι → ℝ) : Set (E → ι → ℝ) :=
  {X | ∀ i, (∀ d, X d i = 0) ∨ (∀ d, H (X d) i + b d i = 0)}

theorem solve_unique {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hh : Positive H)
    {b X Y : E → ι → ℝ} (hx : Solves H p b X) (hy : Solves H p b Y) : X = Y := by
  funext d
  apply (invertible hp hh).1
  ext i
  linarith only [hx d i,hy d i]

theorem solve_exists {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hh : Positive H) (b : E → ι → ℝ) :
    ∃! X, Solves H p b X := by
  choose X hx using fun (d : E) => (invertible hp hh).2 (fun i => -(p i*b d i))
  have hs : Solves H p b X := by
    intro d i
    rw [hx d]
    exact neg_add_cancel _
  exact ⟨X,hs,fun _ h => solve_unique hp hh h hs⟩

omit [Fintype ι] in
/-- Changing one equation leaves all other rows unchanged. -/
theorem preserve {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    {b X : E → ι → ℝ} (hx : Solves H p b X) {v : ι → ℝ} {j : ι}
    (h : Mixed p H v j = 0) {q : ι → ℝ} (hq : q j = p j) (d : E) (c : ℝ) :
    Mixed q H (X d - c • v) j + q j * b d j = 0 := by
  have hp : ∀ y, Mixed q H y j = Mixed p H y j := by
    intro y
    simp [Mixed,hq]
  rw [hp,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,h,hq,smul_zero,sub_zero]
  exact hx d j

theorem decompose [DecidableEq ι] {p : ι → ℝ} {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hh : Positive H)
    {b X : E → ι → ℝ} (hx : Solves H p b X) (i : ι) :
    ∃ Y Z, ∃ l r : ℝ, Solves H (Function.update p i 0) b Y ∧
      Solves H (Function.update p i 1) b Z ∧
      0 ≤ l ∧ 0 ≤ r ∧ l+r=1 ∧ l • Y + r • Z = X := by
  obtain ⟨v,hv,hd,hj⟩ := basis_response hp hh i
  let f := fun d => X d i
  let g := fun d => H (X d) i+b d i
  let Y := fun d => X d - f d • v
  let Z := fun d => X d - (g d / H v i) • v
  let c := 1-p i+p i*H v i
  have hl := sub_nonneg.mpr (hp i).2
  have hr := mul_nonneg (hp i).1 hd.le
  have hc : 0 < c := by
    rcases (hp i).1.eq_or_lt with e|e
    · simp [c,← e]
    exact add_pos_of_nonneg_of_pos hl (mul_pos e hd)
  refine ⟨Y,Z,(1-p i)/c,p i*H v i/c,?_,?_,div_nonneg hl hc.le,
    div_nonneg hr hc.le,?_,?_⟩
  · intro d j
    by_cases e : j = i
    · subst j
      simp [Y,Mixed,hv,f]
    exact preserve hx (hj j e) (Function.update_of_ne e _ _) d _
  · intro d j
    by_cases e : j = i
    · subst j
      simp [Z,Mixed,g,hd.ne']
    exact preserve hx (hj j e) (Function.update_of_ne e _ _) d _
  · rw [← add_div]
    exact div_self hc.ne'
  ext d j
  have hm : (1-p i)*f d + p i*g d=0 := by
    have he := hx d i
    change (1-p i)*f d+p i*H (X d) i+p i*b d i=0 at he
    dsimp only [g]
    linarith only [he]
  simp only [Y,Z,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hc.ne']
  have he : g d / H v i * H v i = g d := div_mul_cancel₀ _ hd.ne'
  dsimp only [c]
  linarith only [congrArg (fun x => x * v j) hm,congrArg (fun x => p i*x*v j) he]

/-- All coordinates can be released successively. The coefficients of
the convex combination are shared by all data directions. -/
theorem hull {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hh : Positive H) {b : E → ι → ℝ}
    (s : Finset ι) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hard : ∀ i, i ∉ s → p i = 0 ∨ p i = 1)
    {X : E → ι → ℝ} (hx : Solves H p b X) :
    X ∈ convexHull ℝ (extremes H b) := by
  classical
  induction s using Finset.induction_on generalizing p X with
  | empty =>
    apply subset_convexHull ℝ (extremes H b)
    intro i
    rcases hard i (by simp) with h|h
    · exact Or.inl fun d => by simpa [Mixed,h] using hx d i
    exact Or.inr fun d => by simpa [Mixed,h] using hx d i
  | @insert i s hi ih =>
    obtain ⟨Y,Z,l,r,hy,hz,hl,hr,hs,he⟩ := decompose hp hh hx i
    have smaller (a : ℝ) (ha : a=0 ∨ a=1) {W : E → ι → ℝ}
        (hw : Solves H (Function.update p i a) b W) :
        W ∈ convexHull ℝ (extremes H b) := by
      apply ih _ _ hw
      · intro j
        by_cases e : j = i
        · subst j
          rcases ha with h|h <;> simp [h]
        simpa [e] using hp j
      intro j hj
      by_cases e : j = i
      · subst j
        simpa using ha
      simpa [e] using hard j (by simp [e,hj])
    rw [← he]
    exact convex_convexHull ℝ _ (smaller 0 (Or.inl rfl) hy)
      (smaller 1 (Or.inr rfl) hz) hl hr hs

/-- Coordinatewise sign information on the linearized reactions and
displacements suffices for a joint convex hull of the response maps. -/
theorem response [AddCommGroup E] [Module ℝ E]
    {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hh : Positive H)
    {b X : E →ₗ[ℝ] (ι → ℝ)}
    (hs : ∀ d i, X d i * (H (X d) i + b d i) ≤ 0) :
    (X : E → ι → ℝ) ∈ convexHull ℝ (extremes H b) := by
  have hv (i : ι) : ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ d,
      (1-t)*X d i + t*(H (X d) i+b d i)=0 := by
    let P : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    exact mixing (P.comp X) (P.comp (H.comp X + b)) (fun d => hs d i)
  choose p hp he using hv
  apply hull hh Finset.univ hp (by simp)
  intro d i
  change (1-p i)*X d i+p i*H (X d) i+p i*b d i=0
  linarith only [he i d]

/-- Substituting these responses into a fixed affine Hessian formula
gives the convex hull of the Hessians from the different active sets. -/
theorem curvature_hull [AddCommGroup E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {H : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hh : Positive H)
    {b X : E →ₗ[ℝ] (ι → ℝ)}
    (hs : ∀ d i, X d i * (H (X d) i + b d i) ≤ 0)
    (D : E → F) (A : (ι → ℝ) →ₗ[ℝ] F) :
    (fun d => D d + A (X d)) ∈
      convexHull ℝ ((fun Y d => D d + A (Y d)) '' extremes H b) := by
  let R : (E → ι → ℝ) → E → F := fun Y d => D d + A (Y d)
  let S := convexHull ℝ (R '' extremes H b)
  have hc : Convex ℝ (R ⁻¹' S) := by
    intro Y hy Z hz l r hl hr h
    change R (l • Y + r • Z) ∈ S
    have e : R (l • Y + r • Z) = l • R Y + r • R Z := by
      ext d
      have eq : l • D d + r • D d = D d := by rw [← add_smul,h,one_smul]
      simp only [R,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_add]
      rw [add_add_add_comm (l • D d),eq]
    rw [e]
    exact convex_convexHull ℝ _ hy hz hl hr h
  have ha : extremes H b ⊆ R ⁻¹' S := by
    intro Y hy
    exact subset_convexHull ℝ _ ⟨Y,hy,rfl⟩
  exact convexHull_min ha hc (response hh hs)

/-- For unit budget the stationarity threshold is independent
of the exponent. Here r is the balance and s is (1+r)^(p-1). -/
theorem unit_budget {A M r s k : ℝ} (hk : 0 < k)
    (moment : k = ((M+1)/2-1)*(1-r)+(M+1)/2*(1+r)*s) :
    A + (1+r) * (A/k * (((M+1)/2-1)-(M+1)/2*s)) = A*(M-1)/k := by
  field_simp
  linarith only [congrArg (fun x => A*x) moment]

end Spectral.RobinChange
