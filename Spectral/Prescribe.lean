import Spectral.Signs

/-! Fill both masses exactly, while keeping all positive Rayleigh
levels within an arbitrary absolute tolerance. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

structure Prescribed (a s R ε : ℝ) (l r : Point) (Q : Space → ℝ) (W : Density) : Prop where
  regular : smoothCore W
  integral : mass W = s
  cost : variation W = R
  ends : EndSigns l r W
  bound : close (form a W) Q ε

theorem prescribe {a C s R ε : ℝ} {l r : Point} {Q : Space → ℝ} (ha : 0 < a)
    (he : 0 < ε) (hl : quarter ≤ l) (hr : r ≤ lastQuarter)
    (hC : 2*C < R - |s|) (h : approximable a l r Q C) :
    ∃ W, Prescribed a s R ε l r Q W := by
  obtain ⟨V,hV,hi,hv,hq⟩ := h _ (half_pos he)
  let b := (R - variation V + (s-mass V))/2
  let d := (R - variation V - (s-mass V))/2
  obtain ⟨hm,hm'⟩ := abs_le.mp (abs_mass V)
  have hb : 0 < b := by unfold b; linarith [neg_le_abs s]
  have hd : 0 < d := by unfold d; linarith [le_abs_self s]
  let η := (ε/2)/(b+d)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨x,y,P,N,hx,hy,hP,hN,hp,hn⟩ := quiet_bumps ha hη
  have left_out (z : Point) (hz : quarter ≤ z) : P z = 0 := by
    apply hP.zero
    rw [Subtype.dist_eq,Real.dist_eq]
    have h₁ : (1:ℝ)/4 ≤ z.val := hz
    exact le_trans (by linarith : (1:ℝ)/8 ≤ z.val-x.val) (le_abs_self _)
  have right_out (z : Point) (hz : z ≤ lastQuarter) : N z = 0 := by
    apply hN.zero
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm]
    have h₁ : z.val ≤ 3/4 := hz
    exact le_trans (by linarith : (1:ℝ)/8 ≤ y.val-z.val) (le_abs_self _)
  have hh := (first_half.trans second_half).le
  have pn (z : Point) : P z = 0 ∨ N z = 0 := by
    rcases le_total quarter z with h|h
    · exact .inl (left_out _ h)
    · exact .inr (right_out _ (h.trans hh))
  let U := b • P + (-d) • N
  have vu (z : Point) : V z = 0 ∨ U z = 0 := by
    by_cases h : z ≤ l ∨ r ≤ z
    · exact .inl (hi _ h)
    · push Not at h
      right
      change b*P z+(-d)*N z = 0
      rw [left_out _ (hl.trans h.1.le),right_out _ (h.2.le.trans hr)]
      ring
  let W := (1:ℝ) • V + (1:ℝ) • U
  have hw (z : Point) : W z = V z + (b*P z-d*N z) := by
    change 1*V z+1*(b*P z+(-d)*N z) = _
    ring
  refine ⟨W,(hV.smul _).add (((hP.regular.smul _).add (hN.regular.smul _)).smul _),
    ?_,?_,?_,?_⟩
  · unfold W U b d
    rw [mass_lin,mass_lin,hP.unit,hN.unit]
    ring
  · unfold W
    rw [variation_disjoint _ _ _ _ vu]
    unfold U
    rw [variation_disjoint _ _ _ _ pn,abs_one,abs_neg,abs_of_pos hb,abs_of_pos hd,
      variation_of_nonneg hP.nonneg,variation_of_nonneg hN.nonneg,hP.unit,hN.unit]
    unfold b d
    ring
  · constructor
    · intro z hz
      rw [hw,hi _ (.inl (hz.trans hl)),right_out _ (hz.trans hh),mul_zero,sub_zero,zero_add]
      exact mul_nonneg hb.le (hP.nonneg z)
    · intro z hz
      rw [hw,hi _ (.inr (hr.trans hz)),left_out _ (hh.trans hz),mul_zero,zero_sub,zero_add]
      exact neg_nonpos.mpr (mul_nonneg hd.le (hN.nonneg z))
    · intro z h₁ h₂ h₃
      rw [hw,hi _ h₃,left_out _ h₁.le,right_out _ h₂.le]
      ring
  · intro u
    have hu : |form a U u| ≤ ε/2*⟪u,u⟫_ℝ := by
      unfold U form
      rw [test_affine (continuous_vector ha)]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos hb,abs_of_pos hd]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hp u) hb.le)
        (mul_le_mul_of_nonneg_left (hn u) hd.le)).trans ?_
      have eq : (b+d)*η = ε/2 := mul_div_cancel₀ _ (add_pos hb hd).ne'
      rw [← add_mul,← mul_assoc,eq]
    have eq : form a W u - Q u = (form a V u-Q u)+form a U u := by
      unfold W form
      rw [test_affine (continuous_vector ha)]
      ring
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add (hq u) hu).trans (by rw [← add_mul,add_halves]))

end Spectral.Dirichlet
