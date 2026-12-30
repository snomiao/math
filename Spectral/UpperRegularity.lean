import Spectral.Regularity

/-! Upper endpoints of the forward range. This file treats the
integrating factor for a rank-one upper profile and a separate
monotonicity test for a lower solution without zeros. -/
noncomputable section
open Set
namespace Spectral.Contrast.Upper

/-- At a flat contact X = v²-K, X'/2 = vv' and K_X = v'² + a²K.
Cauchy--Schwarz then fixes the sign of the shifted upper solution. -/
theorem contact {a K v p : ℝ} (ha : 0 < a) (hk : 0 < K) (hv : 0 < v)
    (h : (v*p)^2 ≤ (v^2-K)*(p^2+a^2*K)) : 0 < p+a*v := by
  have h₁ : p^2 ≤ a^2*(v^2-K) := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [h]
  have h₂ : (-p)^2 < (a*v)^2 := by
    linarith only [h₁, mul_pos (sq_pos_of_pos ha) hk]
  have h₃ : -p < a*v := lt_of_pow_lt_pow_left₀ 2 (by positivity) h₂
  linarith

def shifted (a : ℝ) (u p : ℝ → ℝ) (t : ℝ) := Real.exp (-a*t)*(p t+a*u t)

theorem shifted_deriv {a z w t : ℝ} {u p : ℝ → ℝ}
    (du : HasDerivAt u (p t) t)
    (dp : HasDerivAt p ((a^2-z*w)*u t) t) :
    HasDerivAt (shifted a u p) (Real.exp (-a*t)*(-z*w*u t)) t := by
  unfold shifted
  have h := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert h.mul (dp.add (du.const_mul a)) using 1
  simp only [Pi.add_apply]
  ring

private lemma inc {f : ℝ → ℝ} {l r : ℝ}
    (cf : ContinuousOn f (Icc l r))
    (df : ∀ t ∈ Ioo l r, ∃ v : ℝ, HasDerivAt f v t ∧ 0 ≤ v) :
    MonotoneOn f (Icc l r) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cf
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_,hd,_⟩ := df x hx
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_,hd,h⟩ := df x hx
    rwa [hd.deriv]

/-- Project the lower vector on the direction of its shifted value
at the right end. The scalar projection is the u in this statement. -/
theorem shifted_strict {a α β l r : ℝ} {u p v q w : ℝ → ℝ}
    (ha : 0 < α) (hab : α < β)
    (cu : ContinuousOn u (Icc l r)) (cp : ContinuousOn p (Icc l r))
    (cv : ContinuousOn v (Icc l r)) (cq : ContinuousOn q (Icc l r))
    (ode : ∀ t ∈ Ioo l r, HasDerivAt u (p t) t ∧ HasDerivAt p ((a^2-α*w t)*u t) t ∧
      HasDerivAt v (q t) t ∧ HasDerivAt q ((a^2-β*w t)*v t) t)
    (order : ∀ t ∈ Ioo l r, u t < v t ∧ 0 < v t ∧ w t ≤ 0)
    (strict : ∃ t ∈ Ioo l r, w t < 0)
    (left : p l + a*u l ≤ q l + a*v l) :
    p r + a*u r < q r + a*v r := by
  let f := fun t => shifted a v q t - shifted a u p t
  have hcf : ContinuousOn f (Icc l r) := by
    have h : ContinuousOn (fun t => Real.exp (-a*t)) (Icc l r) := by fun_prop
    exact (h.mul (cq.add (continuousOn_const.mul cv))).sub
      (h.mul (cp.add (continuousOn_const.mul cu)))
  let d := fun t => Real.exp (-a*t)*(-w t)*(β*v t-α*u t)
  have hd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt f (d t) t := by
    obtain ⟨hu,hp,hv,hq⟩ := ode t ht
    unfold f d
    convert (shifted_deriv hv hq).sub (shifted_deriv hu hp) using 1
    ring
  have aux (t : ℝ) (ht : t ∈ Ioo l r) : 0 < β*v t-α*u t := by
    obtain ⟨h₁,h₂,_⟩ := order t ht
    exact sub_pos.mpr ((mul_lt_mul_of_pos_left h₁ ha).trans (mul_lt_mul_of_pos_right hab h₂))
  have m : MonotoneOn f (Icc l r) := by
    apply inc hcf
    intro t ht
    exact ⟨d t,hd t ht,mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (neg_nonneg.mpr (order t ht).2.2)) (aux t ht).le⟩
  obtain ⟨t,ht,hn⟩ := strict
  have ht' : t ∈ Icc l r := Ioo_subset_Icc_self ht
  have ll : 0 ≤ f l :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left left (Real.exp_pos _).le)
  by_contra! neg
  have rr : f r ≤ 0 :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left neg (Real.exp_pos _).le)
  have hm : IsLocalMin f t := by
    apply IsMinOn.isLocalMin _ (Icc_mem_nhds ht.1 ht.2)
    intro x hx
    exact ((m ht' (right_mem_Icc.mpr (ht.1.trans ht.2).le) ht.2.le).trans rr).trans
      (ll.trans (m (left_mem_Icc.mpr (ht.1.trans ht.2).le) hx hx.1))
  have hpos : 0 < d t := mul_pos (mul_pos (Real.exp_pos _) (neg_pos.mpr hn)) (aux t ht)
  exact hpos.ne' (hm.hasDerivAt_eq_zero (hd t ht))

/-- The Wronskian of the positive lower solution and the radial
upper profile is antitone on a nonpositive component. -/
theorem radial_turn {a α β t w r : ℝ} {u p v q : ℝ → ℝ}
    (hu : HasDerivAt u (p t) t) (hp : HasDerivAt p ((a^2-α*w)*u t) t)
    (hv : HasDerivAt v (q t) t) (hq : HasDerivAt q ((a^2-β*w)*v t+r) t)
    (hab : α ≤ β) (hw : w ≤ 0) (h₀ : 0 ≤ u t) (h₁ : 0 ≤ v t) (hr : 0 ≤ r) :
    ∃ d : ℝ, HasDerivAt (fun x => v x*p x-u x*q x) d t ∧ d ≤ 0 := by
  refine ⟨(β-α)*w*u t*v t-u t*r,?_,?_⟩
  · convert (hv.mul hp).sub (hu.mul hq) using 1
    ring
  · have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hw
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h h₀) h₁).trans (mul_nonneg h₀ hr))

theorem turning_bound {l r C : ℝ} {L D : ℝ → ℝ}
    (cl : ContinuousOn L (Icc l r)) (cd : ContinuousOn D (Icc l r))
    (turn : ∀ t ∈ Ioo l r, ∃ d : ℝ, HasDerivAt D d t ∧ d ≤ 0)
    (jet : ∀ t ∈ Ioo l r, ∃ k : ℝ, HasDerivAt L (k*D t) t ∧ k ≤ 0)
    (left : L l ≤ C) (right : L r ≤ C) :
    ∀ t ∈ Icc l r, L t ≤ C := by
  have hm : MonotoneOn (-D) (Icc l r) := by
    apply inc cd.neg
    intro t ht
    obtain ⟨d,hd,h⟩ := turn t ht
    exact ⟨-d,hd.neg,neg_nonneg.mpr h⟩
  intro t ht
  rcases le_total 0 (D t) with h|h
  · have mon : MonotoneOn (-L) (Icc l t) := by
      apply inc (cl.neg.mono (Icc_subset_Icc le_rfl ht.2))
      intro x hx
      have xi : x ∈ Ioo l r := ⟨hx.1,hx.2.trans_le ht.2⟩
      obtain ⟨k,hk,kn⟩ := jet x xi
      have dx := h.trans (neg_le_neg_iff.mp (hm (Ioo_subset_Icc_self xi) ht hx.2.le))
      exact ⟨_,hk.neg,neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg kn dx)⟩
    exact (neg_le_neg_iff.mp (mon (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      ht.1)).trans left
  · have mon : MonotoneOn L (Icc t r) := by
      apply inc (cl.mono (Icc_subset_Icc ht.1 le_rfl))
      intro x hx
      have xi : x ∈ Ioo l r := ⟨ht.1.trans_lt hx.1,hx.2⟩
      obtain ⟨k,hk,kn⟩ := jet x xi
      have dx := (neg_le_neg_iff.mp (hm ht (Ioo_subset_Icc_self xi) hx.1.le)).trans h
      exact ⟨_,hk,mul_nonneg_of_nonpos_of_nonpos kn dx⟩
    exact (mon (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2).trans right

/-- With the profiles in the reverse order the width identity applies
to F = Y-X and the sign test becomes H ≥ 0. -/
theorem radial_ceiling {a α β l r K : ℝ} {w D : ℝ → ℝ}
    (X : Triple a α w) (Y : Triple a β w) (hI : Ioo l r ⊆ inside)
    (cj : ContinuousOn X.J (Icc l r)) (ck : ContinuousOn Y.J (Icc l r))
    (hn : ∀ t ∈ Ioo l r, w t ≤ 0) (hk : 0 < K)
    (hw : ∀ t ∈ Icc l r, K ≤ width Y X t)
    (hh : ∀ t ∈ Ioo l r, 0 ≤ H X Y t)
    (cd : ContinuousOn D (Icc l r))
    (turn : ∀ t ∈ Ioo l r, ∃ d : ℝ, HasDerivAt D d t ∧ d ≤ 0)
    (jet : ∀ t ∈ Ioo l r, ∃ k : ℝ, HasDerivAt (barrier Y X) (k*D t) t ∧ k ≤ 0)
    (hl : barrier Y X l ≤ a^2*K^2) (hr : barrier Y X r ≤ a^2*K^2)
    (e₀ : width Y X l ≤ K ∨ 0 ≤ Y.J l - X.J l)
    (e₁ : width Y X r ≤ K ∨ Y.J r - X.J r ≤ 0)
    (hend : width Y X l ≤ K ∨ width Y X r ≤ K) :
    ∀ t ∈ Icc l r, width Y X t = K := by
  have cw : ContinuousOn (width Y X) (Icc l r) := (Y.cS.sub X.cS).continuousOn
  have cb : ContinuousOn (barrier Y X) (Icc l r) :=
    (cw.mul (X.cK.sub Y.cK).continuousOn).add (((ck.sub cj).pow 2).div_const 4)
  have hb := turning_bound cb cd turn jet hl hr
  intro t ht
  apply le_antisymm _ (hw t ht)
  refine convex_ceiling cw (ck.sub cj)
    (fun x hx => (Y.dS x (hI hx)).sub (X.dS x (hI hx))) ?_ e₀ e₁ hend t ht
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have h : H Y X x ≤ 0 := sub_nonpos.mpr (sub_nonneg.mp (hh x hx))
  exact ⟨_,width_convex Y X (hk.trans_le (hw x hx')) hk.le (hw x hx') h (hn x hx)
    (hb x hx'),(Y.dJ x (hI hx)).sub (X.dJ x (hI hx))⟩

end Spectral.Contrast.Upper
