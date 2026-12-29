import Spectral.Bumps
import Spectral.Cap
import Spectral.Concentration
import Spectral.Mixture
import Spectral.Uniform

/-! Sharp periodic infimum for continuous and smooth signed densities.
The whole construction is in real L². The energy coordinate is f = u'+au
and eigenvalues are defined by their weak equations, with no assumed
existence, convergence or bracketing paths. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.Circle

theorem near_pair {a P N B : ℝ} (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hB : 0 < B) (u : Space)
    (he : ⟪u,u⟫_ℝ < pair (kernel a east) (kernel a west) P N u) :
    ∃ (r : ℝ) (V W : Density), r ≤ 1/2 ∧ Spike east r B V ∧ Spike west r B W ∧
      1 < level (kernel a) volume (P • V + (-N) • W) := by
  let F (x : Point) := ⟪u,kernel a x⟫_ℝ^2
  have hf : Continuous F := (continuous_const.inner (continuous_kernel ha)).pow 2
  let δ := (P*F east - N*F west - ⟪u,u⟫_ℝ)/(2*(P+N))
  change ⟪u,u⟫_ℝ < P*F east - N*F west at he
  have hd : 0 < δ := div_pos (sub_pos.mpr he) (by positivity)
  obtain ⟨d₁,h₁,l₁⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := east)) δ hd
  obtain ⟨d₂,h₂,l₂⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := west)) δ hd
  let r := min (1/2) (min d₁ d₂)
  have hr : 0 < r := lt_min (by norm_num) (lt_min h₁ h₂)
  obtain ⟨V,hv⟩ := spike_exists east (by norm_num [east]) (by norm_num [east]) hr hB
  obtain ⟨W,hw⟩ := spike_exists west (by norm_num [west]) (by norm_num [west]) hr hB
  have h₃ := hv.average F hf (ε := δ) fun y hy =>
    by rw [← Real.dist_eq]; exact l₁ ((lt_min_iff.mp (lt_min_iff.mp hy).2).1)
  have h₄ := hw.average F hf (ε := δ) fun y hy =>
    by rw [← Real.dist_eq]; exact l₂ ((lt_min_iff.mp (lt_min_iff.mp hy).2).2)
  have low : F east - δ ≤ test (kernel a) volume V u := h₃.1
  have high : test (kernel a) volume W u ≤ F west + δ := h₄.2
  have eq : δ * (2*(P+N)) = P*F east-N*F west-⟪u,u⟫_ℝ :=
    div_mul_cancel₀ _ (by positivity)
  have hgt : ⟪u,u⟫_ℝ < test (kernel a) volume (P • V + (-N) • W) u := by
    rw [test_lin ha]
    linarith only [he,eq,mul_le_mul_of_nonneg_left low hp.le,mul_le_mul_of_nonneg_left high hn.le]
  refine ⟨r,V,W,min_le_left _ _,hv,hw,?_⟩
  by_contra! h
  exact hgt.not_ge ((test_le_level _ volume (continuous_kernel ha) _ u).trans
    (mul_le_of_le_one_left real_inner_self_nonneg h))

theorem recover_smooth {a s R : ℝ} (ha : 0 < a) (hs : s < a^2) (hr : phase a s < R) :
    ∃ W : Density, smoothCore W ∧ changes W ∧ mass W = s ∧ first a W ∧ variation W ≤ R := by
  obtain ⟨P,N,p,n,hP,hN,hp,hn,hpa,hM,hm,hR,hL,u,hu⟩ := upper_data ha hs hr
  have hB := div_pos hp hn
  obtain ⟨r,V,W,hhalf,hv,hw,hhi⟩ := near_pair ha hP hN hB u hu
  let L : Density := p • (1 : Density) + (-n) • W
  let H : Density := P • V + (-N) • W
  have leval (x : Point) : L x = p-n*W x := by
    change p*1+(-n)*W x = _
    ring
  have heval (x : Point) : H x = P*V x-N*W x := by
    change P*V x+(-N)*W x = _
    ring
  have hl : level (kernel a) volume L < 1 := by
    apply (uniform_bound ha hp.le L (fun x => ?_)).trans_lt
    · exact (div_lt_iff₀ (sq_pos_of_pos ha)).mpr (by simpa using hpa)
    · rw [leval]
      exact sub_le_self _ (mul_nonneg hn.le (hw.nonneg x))
  have hreg : smoothCore L := (core_one.smul p).add (hw.regular.smul (-n))
  have hreg' : smoothCore H := (hv.regular.smul P).add (hw.regular.smul (-N))
  have hmass1 : mass (1:Density) = 1 := by simp [mass]
  have hlm : mass L = s := by
    unfold L
    rw [mass_lin,hmass1,hw.unit]
    linarith
  have hhm : mass H = s := by
    unfold H
    rw [mass_lin,hv.unit,hw.unit]
    linarith
  have hlv : variation L ≤ R := by
    refine (variation_lin _ _ _ _).trans ?_
    rw [abs_of_pos hp,abs_neg,abs_of_pos hn,variation_of_nonneg (W := 1) (fun _ => zero_le_one),
      variation_of_nonneg hw.nonneg,hw.unit,hmass1]
    linarith
  have hhv : variation H ≤ R := by
    refine (variation_lin _ _ _ _).trans ?_
    rw [abs_of_pos hP,abs_neg,abs_of_pos hN,variation_of_nonneg hv.nonneg,
      variation_of_nonneg hw.nonneg,hw.unit,hv.unit]
    linarith
  have hz := hw.zero east (hhalf.trans antipodes.ge)
  have hz' := hv.zero west (by rw [dist_comm,antipodes]; exact hhalf)
  have hlo : 0 < L east := by rw [leval,hz,mul_zero,sub_zero]; exact hp
  have hho : 0 < H east := by
    rw [heval,hz,mul_zero,sub_zero]
    exact mul_pos hP (hB.trans hv.peak)
  have hln : L west < 0 := by
    rw [leval]
    linarith [(div_lt_iff₀ hn).mp hw.peak]
  have hhn : H west < 0 := by
    rw [heval,hz',mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos hN (hB.trans hw.peak))
  obtain ⟨t,ht,he⟩ := crossing ha L H hl hhi
  have hb := mix_bounds hlm hhm hlv hhv t ht
  exact ⟨mix L H t,(hreg.smul _).add (hreg'.smul _),mix_signed hlo hho hln hhn t ht,
    hb.1,he,hb.2⟩

def costs (C : Density → Prop) (a s : ℝ) : Set ℝ :=
  {r | ∃ W : Density, C W ∧ changes W ∧ mass W = s ∧ first a W ∧ variation W = r}

/-- This includes the core, all smooth periodic densities, and all continuous
densities as choices of C. Only containment of the explicit core is used. -/
theorem diagram (C : Density → Prop) (hC : ∀ W, smoothCore W → C W)
    {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (s < a^2 → IsGLB (costs C a s) (phase a s) ∧ phase a s ∉ costs C a s) ∧
    (a^2 ≤ s → costs C a s = ∅) := by
  have lb : ∀ r ∈ costs C a s, phase a s < r := by
    rintro _ ⟨W,_,hw,hm,he,rfl⟩
    rw [← hm]
    exact strict_cost ha W hw he
  constructor
  · intro hs
    refine ⟨⟨fun _ h => (lb _ h).le,?_⟩,fun h => (lb _ h).false⟩
    intro z hz
    by_contra! h
    obtain ⟨R,hr,hr'⟩ := exists_between h
    obtain ⟨W,hW,hw,hm,he,hv⟩ := recover_smooth ha hs hr
    exact (hv.trans_lt hr').not_ge (hz (show variation W ∈ costs C a s from
      ⟨W,hC W hW,hw,hm,he,rfl⟩))
  · intro hs
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨W,_,hw,hm,he,_⟩
    rw [← hm] at hs
    exact (cap ha W hw.2 he).not_ge hs

end Spectral.Circle
