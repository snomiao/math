import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact minimax principle and its application to the two
signed principal levels. Only continuity of each evaluation is
needed on the ambient space of weights. -/

noncomputable section
open Set
namespace Spectral.EdgeMinimax

variable {W I : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]

/-- A common lower bound for every mixture of finitely many
evaluations can be attained simultaneously by a single weight. -/
theorem simultaneous {K : Set W} (compact : IsCompact K) (cv : Convex ℝ K)
    (F : I → W →ₗ[ℝ] ℝ) (cont : ∀ i, Continuous (F i)) (c : ℝ)
    (mix : ∀ (s : Finset I) (p : s → ℝ), (∀ i, 0 ≤ p i) →
      ∃ w ∈ K, (∑ i, p i)*c ≤ ∑ i, p i*F i w) :
    ∃ w ∈ K, ∀ i, c ≤ F i w := by
  classical
  let S (i : I) := {w | c ≤ F i w}
  have closed (i : I) : IsClosed (S i) := isClosed_le continuous_const (cont i)
  suffices (K ∩ ⋂ i, S i).Nonempty by
    obtain ⟨w,hw,h⟩ := this
    exact ⟨w,hw,mem_iInter.mp h⟩
  apply compact.inter_iInter_nonempty S closed
  intro s
  let V : W →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i : s => F i)
  let base : s → ℝ := fun _ => c
  have con : Continuous V := continuous_pi fun i => cont i
  by_contra hn
  have hd : Disjoint (V '' K) (Ici base) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ hv
    exact hn ⟨w,hw,mem_iInter₂.mpr (fun i hi => hv ⟨i,hi⟩)⟩
  obtain ⟨l,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_compact_closed (cv.linear_image V) (compact.image con)
      (convex_Ici base) isClosed_Ici hd
  let e (i : s) : s → ℝ := Pi.single i 1
  let p (i : s) := l (e i)
  have b := hv base (mem_Ici.mpr le_rfl)
  have hp (i : s) : 0 ≤ p i := by
    by_contra! hi
    let a := (l base-v)/(-p i)
    have ha : 0 < a := div_pos (sub_pos.mpr b) (neg_pos.mpr hi)
    have h : base + a • e i ∈ Ici base := by
      intro j
      have he : 0 ≤ e i j := by
        simp only [e, Pi.single_apply]
        split <;> simp
      exact le_add_of_nonneg_right (mul_nonneg ha.le he)
    have h' := hv _ h
    rw [map_add,map_smul,smul_eq_mul] at h'
    have hh : a*(-p i) = l base-v := div_mul_cancel₀ _ (neg_ne_zero.mpr hi.ne)
    change v < l base+a*p i at h'
    linarith
  have eval (y : s → ℝ) : l y = ∑ i, p i*y i := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have eq : Pi.single i (y i) = y i • e i := by
      ext j
      simp [e, Pi.single_apply]
    rw [eq,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨w,hw,he⟩ := mix s p hp
  have h := hu (V w) ⟨w,hw,rfl⟩
  rw [eval] at b h
  rw [Finset.sum_mul] at he
  exact ((h.trans huv).trans b).not_ge he

theorem mixtures {ι : Type*} [Fintype ι] (p t : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) ≤
    (Real.sqrt (∑ i, p i * t i ^2) + Real.sqrt (∑ i, p i * (1-t i)^2))^2 := by
  let a := fun i => p i * t i ^2
  let b := fun i => p i * (1-t i)^2
  let c := fun i => p i * t i * (1-t i)
  have ha : ∀ i ∈ Finset.univ, 0 ≤ a i :=
    fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hb : ∀ i ∈ Finset.univ, 0 ≤ b i :=
    fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hc : ∀ i ∈ Finset.univ, c i^2 = a i * b i := by
    intro i _
    dsimp [c,a,b]
    ring
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ ha hb hc
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg ha)] at h'
  have e : (∑ i, p i) = (∑ i, a i) + (∑ i, b i) + 2*(∑ i, c i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [a,b,c]
    ring
  change _ ≤ (Real.sqrt (∑ i, a i)+ Real.sqrt (∑ i, b i))^2
  rw [e,add_sq,Real.sq_sqrt (Finset.sum_nonneg ha),Real.sq_sqrt (Finset.sum_nonneg hb)]
  linarith only [(le_abs_self _).trans h']

omit [TopologicalSpace W] [AddCommGroup W] [Module ℝ W] in
theorem scale_test {A B c : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {K : Set W} (f g : W → ℝ)
    (each : ∀ t ∈ Icc (0:ℝ) 1, ∃ w ∈ K, c ≤ t^2*f w+(1-t)^2*g w) :
    ∃ w ∈ K, (Real.sqrt A + Real.sqrt B)^2*c ≤ A*f w+B*g w := by
  have hp : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hq : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · obtain ⟨w,hw,_⟩ := each 0 (by simp)
    have hp0 : Real.sqrt A = 0 := by linarith
    have hq0 : Real.sqrt B = 0 := by linarith
    exact ⟨w,hw,by simp [(Real.sqrt_eq_zero ha).mp hp0,
      (Real.sqrt_eq_zero hb).mp hq0]⟩
  obtain ⟨w,hw,he⟩ := each (Real.sqrt A / (Real.sqrt A + Real.sqrt B))
    ⟨div_nonneg hp h.le, (div_le_one h).mpr (by linarith)⟩
  refine ⟨w,hw,?_⟩
  have eq : 1 - Real.sqrt A / (Real.sqrt A + Real.sqrt B) =
      Real.sqrt B / (Real.sqrt A + Real.sqrt B) := by field_simp; ring
  rw [eq,div_pow,div_pow,Real.sq_sqrt ha, Real.sq_sqrt hb] at he
  field_simp at he
  linarith only [he]

/-- The gap duality principle. If every scalar mixture of the
two Rayleigh tests has support at least c, one weight realizes
harmonic mean divided by two at least c on those same tests. -/
theorem gap {K : Set W} (compact : IsCompact K) (cv : Convex ℝ K)
    (f g : W →ₗ[ℝ] ℝ) (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (hc : 0 < c)
    (each : ∀ t ∈ Icc (0:ℝ) 1, ∃ w ∈ K, c ≤ t^2*f w+(1-t)^2*g w) :
    ∃ w ∈ K, 0 < f w ∧ 0 < g w ∧ c ≤ f w*g w/(f w+g w) := by
  let F : Icc (0:ℝ) 1 → W →ₗ[ℝ] ℝ := fun i =>
    (i.val^2) • f + ((1-i.val)^2) • g
  have hF (i) : Continuous (F i) :=
    (continuous_const.mul hf).add (continuous_const.mul hg)
  have h : ∃ w ∈ K, ∀ i, c ≤ F i w := by
    apply simultaneous compact cv F hF
    intro s p hp
    let t : s → ℝ := fun i => i.val.val
    have ha : 0 ≤ ∑ i, p i*t i^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (sq_nonneg _)
    have hb : 0 ≤ ∑ i, p i*(1-t i)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (sq_nonneg _)
    obtain ⟨w,hw,he⟩ := scale_test ha hb f g each
    refine ⟨w,hw,(mul_le_mul_of_nonneg_right (mixtures p t hp) hc.le).trans ?_⟩
    refine he.trans_eq ?_
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    change p i*t i^2*f w+p i*(1-t i)^2*g w =
      p i*(t i^2*f w+(1-t i)^2*g w)
    ring
  obtain ⟨w,hw,hh⟩ := h
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c ≤ t^2*f w+(1-t)^2*g w :=
    hh ⟨t,ht⟩
  have hp : 0 < f w := hc.trans_le (by simpa using hs 1 (by simp))
  have hq : 0 < g w := hc.trans_le (by simpa using hs 0 (by simp))
  have ht := add_pos hp hq
  refine ⟨w,hw,hp,hq,(hs (g w/(f w+g w))
    ⟨div_nonneg hq.le ht.le, (div_le_one ht).mpr (by linarith)⟩).trans_eq ?_⟩
  field_simp
  ring

/-- A convex family of tests as used in the difference
of the two reciprocal edges. -/
theorem family {K : Set W} (compact : IsCompact K) (cv : Convex ℝ K)
    (ne : K.Nonempty)
    {D : Set (W →ₗ[ℝ] ℝ)} (cd : Convex ℝ D)
    (cont : ∀ f ∈ D, Continuous f) {c : ℝ}
    (each : ∀ f ∈ D, ∃ w ∈ K, c ≤ f w) :
    ∃ w ∈ K, ∀ f ∈ D, c ≤ f w := by
  classical
  suffices h : ∃ w ∈ K, ∀ f : D, c ≤ f.val w by
    obtain ⟨w,hw,h⟩ := h
    exact ⟨w,hw,fun f hf => h ⟨f,hf⟩⟩
  apply simultaneous compact cv (fun i : D => i.val) (fun i => cont _ i.property)
  intro s p hp
  let m := ∑ i, p i
  have hm : 0 ≤ m := Finset.sum_nonneg (fun i _ => hp i)
  rcases hm.eq_or_lt with h | h
  · have hz (i : s) : p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm i (Finset.mem_univ _)
    obtain ⟨w,hw⟩ := ne
    exact ⟨w,hw,by simp [hz]⟩
  have hs : ∑ i, m⁻¹*p i = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'
  have hl : (∑ i : s, (m⁻¹*p i) • i.val.val) ∈ D :=
    cd.sum_mem (fun i _ => mul_nonneg (inv_pos.mpr h).le (hp i)) hs
      (fun i _ => i.val.property)
  obtain ⟨w,hw,he⟩ := each _ hl
  refine ⟨w,hw,?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum] at he
  exact (le_inv_mul_iff₀ h).mp he

end Spectral.EdgeMinimax
