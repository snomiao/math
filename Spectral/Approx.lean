import Spectral.Ordered

/-! Quadratic forms close to a scaled orthogonal projection.
All estimates are absolute operator-norm estimates, including on the kernel. -/
noncomputable section
open Set Module Submodule
open scoped InnerProductSpace
namespace Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q T : H → ℝ} {E : Submodule ℝ H} {c δ ε : ℝ}

def Near (Q : H → ℝ) (E : Submodule ℝ H) (c δ : ℝ) : Prop :=
  ∀ v ∈ E, ∀ w ∈ Eᗮ, |Q (v+w) - c*⟪v,v⟫_ℝ| ≤ δ*⟪v+w,v+w⟫_ℝ

theorem Near.lower (h : Near Q E c δ) (v : H) (hv : v ∈ E) :
    (c-δ)*⟪v,v⟫_ℝ ≤ Q v := by
  have e := (abs_le.mp (h v hv 0 (zero_mem _))).1
  rw [add_zero] at e
  linarith

theorem Near.outside (h : Near Q E c δ) (v : H) (hv : v ∈ Eᗮ) :
    Q v ≤ δ*⟪v,v⟫_ℝ := by
  simpa using (abs_le.mp (h 0 (zero_mem _) v hv)).2

theorem Near.bounds [FiniteDimensional ℝ E] (h : Near Q E c δ) (hc : 0 ≤ c) (u : H) :
    -(δ*⟪u,u⟫_ℝ) ≤ Q u ∧ Q u ≤ (c+δ)*⟪u,u⟫_ℝ := by
  obtain ⟨v,hv,w,hw,rfl⟩ := exists_add_mem_mem_orthogonal (K := E) u
  have eq : ⟪v+w,v+w⟫_ℝ = ⟪v,v⟫_ℝ + ⟪w,w⟫_ℝ := by
    have hz := inner_right_of_mem_orthogonal hv hw
    simp only [inner_add_left,inner_add_right,real_inner_comm v w,hz,add_zero,zero_add]
  obtain ⟨lo,hi⟩ := abs_le.mp (h v hv w hw)
  rw [eq] at lo hi ⊢
  constructor
  · linarith only [lo,mul_nonneg hc (real_inner_self_nonneg (x := v))]
  · linarith only [hi,mul_nonneg hc (real_inner_self_nonneg (x := w))]

theorem Near.complete_band [FiniteDimensional ℝ E] (h : Near Q E c δ) (hc : 0 ≤ c)
    (hd : 0 ≤ δ) {n : ℕ} (hn : n < finrank ℝ E) :
    c-δ ≤ rho Q n ∧ rho Q n ≤ c+δ := by
  have hb : boundedForm Q := ⟨_,fun v => (h.bounds hc v).2⟩
  exact ⟨rho_lower hb E hn h.lower,rho_upper ⟨add_nonneg hc hd,⊥,inferInstance,by simp,
    fun v _ => (h.bounds hc v).2⟩⟩

theorem Near.beyond [FiniteDimensional ℝ E] (h : Near Q E c δ) (hd : 0 ≤ δ)
    {n : ℕ} (hn : finrank ℝ E ≤ n) : rho Q n ≤ δ :=
  rho_upper ⟨hd,E,inferInstance,hn,h.outside⟩

theorem Near.enlarge {e : H} (h : Near Q E 1 δ) (he : e ∈ Eᗮ) (hu : ‖e‖ = 1)
    (ht : ∀ u, |T u - (Q u + ⟪u,e⟫_ℝ^2)| ≤ ε*⟪u,u⟫_ℝ) :
    Near T (E ⊔ span ℝ {e}) 1 (δ+ε) := by
  intro v hv w hw
  have h₁ : w ∈ Eᗮ := orthogonal_le (le_sup_left : E ≤ E ⊔ span ℝ {e}) hw
  have h₂ : w ∈ (span ℝ {e})ᗮ :=
    orthogonal_le (le_sup_right : span ℝ {e} ≤ E ⊔ span ℝ {e}) hw
  have hwe : ⟪w,e⟫_ℝ = 0 := by
    rw [real_inner_comm,mem_orthogonal_singleton_iff_inner_right.mp h₂]
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hv
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
  have hxe := inner_right_of_mem_orthogonal hx he
  have ee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hvv : ⟪x+b • e,x+b • e⟫_ℝ = ⟪x,x⟫_ℝ+b^2 := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x e,hxe,ee]
    ring
  have hve : ⟪x+b • e+w,e⟫_ℝ = b := by
    rw [inner_add_left,inner_add_left,real_inner_smul_left,hxe,hwe,ee]
    ring
  have a := h x hx (b • e + w) (add_mem (Eᗮ.smul_mem b he) h₁)
  rw [← add_assoc] at a
  have t := ht (x+b • e+w)
  rw [hve] at t
  rw [hvv,abs_le]
  obtain ⟨al,au⟩ := abs_le.mp a
  obtain ⟨tl,tu⟩ := abs_le.mp t
  constructor <;> linarith

theorem Near.perturb (h : Near Q E 1 δ) (hc : 0 ≤ c)
    (ht : ∀ u, |T u - c*Q u| ≤ ε*⟪u,u⟫_ℝ) :
    Near T E c (c*δ+ε) := by
  intro v hv w hw
  have h₁ := h v hv w hw
  have h₂ := ht (v+w)
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨d,e⟩ := abs_le.mp h₂
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a hc,
    mul_le_mul_of_nonneg_left b hc,d,e]

end Spectral
