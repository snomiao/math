import Spectral.Cluster

/-! Local directions and small forms on disjoint subintervals. -/
noncomputable section
open Set Real MeasureTheory Module Submodule
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def coordinate (a : ℝ) (u : Space) (x : Point) : ℝ :=
  exp (a*x) * ⟪u,vector a x⟫_ℝ

theorem coord_eq {a : ℝ} (ha : 0 < a) (u : Space) (x : Point) :
    coordinate a u x =
      ⟪u,primitive a x⟫_ℝ - size a x/size a 1*⟪u,primitive a 1⟫_ℝ := by
  rw [coordinate,bridge ha,real_inner_smul_right,mul_inv_cancel_left₀ (exp_pos _).ne',
    inner_sub_right,real_inner_smul_right]

theorem coord_add (a : ℝ) (u v : Space) (x : Point) :
    coordinate a (u+v) x = coordinate a u x + coordinate a v x := by
  simp [coordinate,inner_add_left,mul_add]

theorem coord_smul (a b : ℝ) (u : Space) (x : Point) :
    coordinate a (b • u) x = b * coordinate a u x := by
  simp only [coordinate,real_inner_smul_left,mul_left_comm]

def off (a : ℝ) (l r : Point) (u : Space) : Prop :=
  ∀ x : Point, x ≤ l ∨ r ≤ x → coordinate a u x = 0

def blank (a : ℝ) (l r : Point) (u : Space) : Prop :=
  ∀ x : Point, l ≤ x → x ≤ r → coordinate a u x = 0

theorem before_blank {a : ℝ} {l r s : Point} {u : Space}
    (h : off a l r u) : blank a r s u := fun x hl _ => h x (.inr hl)

theorem after_blank {a : ℝ} {l r s : Point} {u : Space}
    (h : off a r s u) : blank a l r u := fun x _ hr => h x (.inl hr)

structure Window (a : ℝ) (l r : Point) (U : Submodule ℝ Space) (k : ℕ) : Prop where
  finite : FiniteDimensional ℝ U
  dim : finrank ℝ U = k
  vanishes : ∀ u ∈ U, off a l r u
  dual : ∀ u, blank a l r u → u ∈ Uᗮ

structure LocalVector (a : ℝ) (l r : Point) (v : Space) : Prop where
  ne : v ≠ 0
  vanishes : off a l r v
  dual : ∀ u, blank a l r u → ⟪u,v⟫_ℝ = 0

theorem Window.push {a : ℝ} {l r s : Point} {U : Submodule ℝ Space} {k : ℕ} {v : Space}
    (h : Window a l r U k) (hv : LocalVector a r s v) (hl : l ≤ r) (hr : r ≤ s) :
    Window a l s (U ⊔ span ℝ {v}) (k+1) := by
  letI := h.finite
  have he := h.dual v (after_blank hv.vanishes)
  refine ⟨inferInstance,(enlarge_dim U he hv.ne).trans (by rw [h.dim]),?_,?_⟩
  · intro w hw x hx
    obtain ⟨u,hu,z,hz,rfl⟩ := mem_sup.mp hw
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    have hu' := h.vanishes u hu x (hx.imp_right (fun he => hr.trans he))
    have hv' := hv.vanishes x (hx.imp_left (fun he => he.trans hl))
    rw [coord_add,coord_smul,hu',hv',mul_zero,add_zero]
  · intro u hb
    have hu := h.dual u (fun x hx hx' => hb x hx (hx'.trans hr))
    have hv' := hv.dual u (fun x hx hx' => hb x (hl.trans hx) hx')
    apply (mem_orthogonal' _ _).mpr
    intro y hy
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    rw [inner_add_right,(U.mem_orthogonal' _).mp hu w hw,real_inner_smul_right,hv',mul_zero,zero_add]

/-- A localized quadratic form squeezed between the Rayleigh quotient
on a trial subspace and the energy of a projection of the same rank. -/
structure Band (a : ℝ) (l r : Point) (k : ℕ) (c d : ℝ) (Q : Space → ℝ) : Prop where
  lower : ∃ E, Window a l r E k ∧ ∀ u ∈ E, d*⟪u,u⟫_ℝ ≤ Q u
  upper : ∃ S, Window a l r S k ∧ ∀ v ∈ S, ∀ w ∈ Sᗮ, Q (v+w) ≤ c*⟪v,v⟫_ℝ
  local_eq : ∀ u v, blank a l r v → Q (u+v) = Q u

structure Cell (a : ℝ) (l r : Point) (c d : ℝ) (Q : Space → ℝ) : Prop where
  lower : ∃ v, LocalVector a l r v ∧ ∀ t : ℝ, d*⟪t • v,t • v⟫_ℝ ≤ Q (t • v)
  upper : ∃ e, LocalVector a l r e ∧ ∀ u, Q u * ⟪e,e⟫_ℝ ≤ c*⟪u,e⟫_ℝ^2
  local_eq : ∀ u v, blank a l r v → Q (u+v) = Q u

theorem zero_band (a : ℝ) (l r : Point) (c d : ℝ) : Band a l r 0 c d (fun _ => 0) := by
  have h : Window a l r ⊥ 0 := by
    refine ⟨inferInstance,by simp,?_,fun _ _ => by simp⟩
    intro v hv x _
    simp [show v = 0 from hv,coordinate]
  exact ⟨⟨⊥,h,fun u hu => by simp [show u = 0 from hu]⟩,
    ⟨⊥,h,fun v hv _ _ => by simp [show v = 0 from hv]⟩,fun _ _ _ => rfl⟩

theorem orth_sq {u v : Space} (h : ⟪u,v⟫_ℝ = 0) (b : ℝ) :
    ⟪u+b • v,u+b • v⟫_ℝ = ⟪u,u⟫_ℝ + b^2*⟪v,v⟫_ℝ := by
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u v,h]
  ring

theorem Band.push {a c d : ℝ} {l r s : Point} {k : ℕ} {Q T : Space → ℝ}
    (h : Band a l r k c d Q) (hc : Cell a r s c d T) (hl : l ≤ r) (hr : r ≤ s) :
    Band a l s (k+1) c d (fun u => Q u + T u) := by
  constructor
  · obtain ⟨E,hE,lo⟩ := h.lower
    obtain ⟨v,hv,hlo⟩ := hc.lower
    refine ⟨_,hE.push hv hl hr,?_⟩
    intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hz
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hw
    have hu' : blank a r s u := before_blank (hE.vanishes u hu)
    have h₁ : blank a l r (b • v) := by
      intro x hx hx'
      rw [coord_smul,after_blank hv.vanishes x hx hx',mul_zero]
    rw [h.local_eq u _ h₁,add_comm u (b • v),hc.local_eq _ _ hu',add_comm (b • v) u,
      orth_sq (hv.dual u hu')]
    have hb := hlo b
    rw [real_inner_smul_right,real_inner_smul_left] at hb
    linarith only [lo u hu,hb]
  · obtain ⟨S,hS,hi⟩ := h.upper
    obtain ⟨e,he,hup⟩ := hc.upper
    refine ⟨_,hS.push he hl hr,?_⟩
    intro z hz w hw
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_sup.mp hz
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
    have hue := he.dual u (before_blank (hS.vanishes u hu))
    have h₁ : w ∈ Sᗮ := orthogonal_le (le_sup_left : S ≤ S ⊔ span ℝ {e}) hw
    have h₂ : ⟪w,e⟫_ℝ = 0 := (mem_orthogonal' _ _).mp hw e
      (mem_sup_right (mem_span_singleton_self e))
    have h₃ := hi u hu (b • e + w)
      (add_mem (Sᗮ.smul_mem b (hS.dual e (after_blank he.vanishes))) h₁)
    have ht : T (u+b • e+w) ≤ c*(b^2*⟪e,e⟫_ℝ) := by
      apply le_of_mul_le_mul_right _ (real_inner_self_pos.mpr he.ne)
      refine (hup _).trans (le_of_eq ?_)
      rw [inner_add_left,inner_add_left,hue,real_inner_smul_left,h₂]
      ring
    rw [← add_assoc] at h₃
    rw [orth_sq hue,mul_add]
    exact add_le_add h₃ ht
  · intro u v hv
    rw [h.local_eq u v (fun _ h₁ h₂ => hv _ h₁ (h₂.trans hr)),
      hc.local_eq u v (fun _ h₁ h₂ => hv _ (hl.trans h₁) h₂)]

end Spectral.Dirichlet
