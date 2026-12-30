import Spectral.Transversality
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A maximum principle for the squared profiles in the proof of
sharp regularity. We work directly with nonpositive weights on an
interval, so zeros inside the interval are permitted. -/
noncomputable section
open Set
namespace Spectral.Contrast

/-- If L is above the boundary bound then D increases strictly,
and the derivative of L has the weak sign of D. -/
theorem boundary_max {a b C : ℝ} {L D : ℝ → ℝ}
    (cL : ContinuousOn L (Icc a b)) (cD : ContinuousOn D (Icc a b))
    (ha : L a ≤ C) (hb : L b ≤ C)
    (jets : ∀ x ∈ Ioo a b, C < L x → ∃ u v : ℝ, HasDerivAt L u x ∧
      HasDerivAt D v x ∧ 0 < v ∧ (0 ≤ D x → 0 ≤ u) ∧ (D x ≤ 0 → u ≤ 0)) :
    ∀ x ∈ Icc a b, L x ≤ C := by
  intro x hx
  by_contra! h
  let F := fun t => (L t-C)*Real.exp |D t|
  have cf : ContinuousOn F (Icc a b) :=
    (cL.sub continuousOn_const).mul (Real.continuous_exp.comp_continuousOn cD.abs)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ cf
  have hp : 0 < F z := (mul_pos (sub_pos.mpr h) (Real.exp_pos _)).trans_le (hm hx)
  have hz' : C < L z := sub_pos.mp (pos_of_mul_pos_left hp (Real.exp_pos _).le)
  have hi : z ∈ Ioo a b := by
    constructor
    · exact hz.1.lt_of_ne (fun he => (he ▸ ha : L z ≤ C).not_gt hz')
    · exact hz.2.lt_of_ne (fun he => (he ▸ hb : L z ≤ C).not_gt hz')
  obtain ⟨u,v,hl,hd,hv,h₁,h₂⟩ := jets z hi hz'
  have branch (G : ℝ → ℝ) (hg : ∀ t, G t ≤ |D t|) (he : G z = |D z|) :
      IsLocalMax (fun t => (L t-C)*Real.exp (G t)) z := by
    apply IsMaxOn.isLocalMax _ (Icc_mem_nhds hi.1 hi.2)
    intro t ht
    change (L t-C)*Real.exp (G t) ≤ (L z-C)*Real.exp (G z)
    rw [he]
    rcases le_total (L t) C with ht'|ht'
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht')
        (Real.exp_pos _).le) hp.le
    · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hg t))
        (sub_nonneg.mpr ht')) (hm ht)
  rcases le_total 0 (D z) with hD|hD
  · have eq := (branch D (fun _ => le_abs_self _) (abs_of_nonneg hD).symm).hasDerivAt_eq_zero
      ((hl.sub_const C).mul hd.exp)
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (h₁ hD) (Real.exp_pos _).le)
      (mul_pos (sub_pos.mpr hz') (mul_pos (Real.exp_pos _) hv))).ne' eq
  · have eq := (branch (fun t => -D t) (fun t => neg_le_abs _) (abs_of_nonpos hD).symm
      ).hasDerivAt_eq_zero ((hl.sub_const C).mul hd.neg.exp)
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (h₂ hD) (Real.exp_pos _).le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hz') (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (neg_neg_of_pos hv)))).ne eq

variable {a α β : ℝ} {w : ℝ → ℝ} (X : Triple a α w) (Y : Triple a β w)

def width (t : ℝ) := X.S t - Y.S t
def angular (t : ℝ) := X.S t*Y.J t - Y.S t*X.J t
def barrier (t : ℝ) := width X Y t*(Y.K t-X.K t) + (X.J t-Y.J t)^2/4
def radial (t : ℝ) := X.S t * width X Y t
def comparison (t : ℝ) := angular X Y t / Real.sqrt (radial X Y t)

lemma barrier_deriv {t : ℝ} (ht : t ∈ inside) :
    HasDerivAt (barrier X Y) (-(β-α)*w t*angular X Y t) t := by
  have hw := (X.dS t ht).sub (Y.dS t ht)
  have hk := (Y.dK t ht).sub (X.dK t ht)
  have hj := (X.dJ t ht).sub (Y.dJ t ht)
  unfold barrier width angular
  convert (hw.mul hk).add ((hj.pow 2).div_const 4) using 1
  simp only [Pi.sub_apply]
  ring

lemma angular_deriv {t : ℝ} (ht : t ∈ inside) :
    HasDerivAt (angular X Y)
      (2*(X.S t*Y.K t-Y.S t*X.K t)-2*(β-α)*w t*X.S t*Y.S t) t := by
  unfold angular
  convert ((X.dS t ht).mul (Y.dJ t ht)).sub
    ((Y.dS t ht).mul (X.dJ t ht)) using 1
  ring

lemma width_identity (t : ℝ) :
    2 * width X Y t *
      (2*(X.K t+(a^2-α*w t)*X.S t)-2*(Y.K t+(a^2-β*w t)*Y.S t))
      -(X.J t-Y.J t)^2 =
    4*(a^2*(width X Y t)^2 + w t*H X Y t*width X Y t - barrier X Y t) := by
  unfold width barrier H
  unfold width
  ring


private lemma sqrt_div_positive {A B : ℝ → ℝ} {u v t : ℝ}
    (ha : HasDerivAt A u t) (hb : HasDerivAt B v t)
    (hp : 0 < B t) (h : 0 < 2*B t*u-A t*v) :
    ∃ s : ℝ, HasDerivAt (fun x => A x / Real.sqrt (B x)) s t ∧ 0 < s := by
  have hq := Real.sqrt_pos_of_pos hp
  refine ⟨_,ha.div (hb.sqrt hp.ne') hq.ne',div_pos ?_ (sq_pos_of_pos hq)⟩
  apply pos_of_mul_pos_left _ (by positivity : (0:ℝ) ≤ 2*Real.sqrt (B t))
  change 0 < (u*Real.sqrt (B t)-A t*(v/(2*Real.sqrt (B t))))*(2*Real.sqrt (B t))
  rw [sub_mul,mul_assoc (A t),div_mul_cancel₀ _ (by positivity)]
  rw [show u*Real.sqrt (B t)*(2*Real.sqrt (B t)) = 2*(Real.sqrt (B t))^2*u by ring,
    Real.sq_sqrt hp.le]
  exact h

lemma comparison_deriv {t : ℝ} (ht : t ∈ inside)
    (hα : α ≤ β) (hn : w t ≤ 0) (hy : 0 ≤ Y.S t) (hw : 0 < width X Y t)
    (hc : (X.J t)^2 ≤ 4*X.S t*X.K t) (hl : 0 < barrier X Y t) :
    ∃ s : ℝ, HasDerivAt (comparison X Y) s t ∧ 0 < s := by
  have hx : 0 < X.S t := hy.trans_lt (sub_pos.mp hw)
  have hrad : HasDerivAt (radial X Y)
      (X.J t*width X Y t+X.S t*(X.J t-Y.J t)) t :=
    (X.dS t ht).mul ((X.dS t ht).sub (Y.dS t ht))
  refine sqrt_div_positive (angular_deriv X Y ht) hrad (mul_pos hx hw) ?_
  have alg :
      2*radial X Y t*(2*(X.S t*Y.K t-Y.S t*X.K t)-2*(β-α)*w t*X.S t*Y.S t)
        -angular X Y t*(X.J t*width X Y t+X.S t*(X.J t-Y.J t)) =
      4*(X.S t)^2*barrier X Y t+(width X Y t)^2*(4*X.S t*X.K t-(X.J t)^2)
        +4*(β-α)*(-w t)*(X.S t)^2*width X Y t*Y.S t := by
    unfold radial angular barrier width
    ring
  rw [alg]
  have h₁ := sub_nonneg.mpr hc
  have h₂ := sub_nonneg.mpr hα
  have h₃ := neg_nonneg.mpr hn
  positivity


variable {l r K : ℝ}

/-- The angular comparison controls the whole interval even if the
weight vanishes between negative components. -/
theorem barrier_bound (hI : Ioo l r ⊆ inside) (hα : α ≤ β)
    (cj : ContinuousOn X.J (Icc l r)) (ck : ContinuousOn Y.J (Icc l r))
    (hn : ∀ t ∈ Ioo l r, w t ≤ 0) (hy : ∀ t ∈ Icc l r, 0 ≤ Y.S t)
    (hw : ∀ t ∈ Icc l r, 0 < width X Y t)
    (hc : ∀ t ∈ Ioo l r, (X.J t)^2 ≤ 4*X.S t*X.K t)
    (hl : barrier X Y l ≤ a^2*K^2) (hr : barrier X Y r ≤ a^2*K^2) :
    ∀ t ∈ Icc l r, barrier X Y t ≤ a^2*K^2 := by
  have hrad (t : ℝ) (ht : t ∈ Icc l r) : 0 < radial X Y t :=
    mul_pos ((hy t ht).trans_lt (sub_pos.mp (hw t ht))) (hw t ht)
  have cw : ContinuousOn (width X Y) (Icc l r) := (X.cS.sub Y.cS).continuousOn
  have cl : ContinuousOn (barrier X Y) (Icc l r) :=
    (cw.mul (Y.cK.sub X.cK).continuousOn).add (((cj.sub ck).pow 2).div_const 4)
  have ca : ContinuousOn (angular X Y) (Icc l r) :=
    (X.cS.continuousOn.mul ck).sub (Y.cS.continuousOn.mul cj)
  have cr : ContinuousOn (radial X Y) (Icc l r) := X.cS.continuousOn.mul cw
  have cd : ContinuousOn (comparison X Y) (Icc l r) :=
    ca.div cr.sqrt (fun t ht => (Real.sqrt_pos_of_pos (hrad t ht)).ne')
  apply boundary_max cl cd hl hr
  intro t ht h
  have ht' : t ∈ Icc l r := Ioo_subset_Icc_self ht
  have hp : 0 < barrier X Y t := lt_of_le_of_lt (by positivity) h
  obtain ⟨s,hs,hp'⟩ := comparison_deriv X Y (hI ht) hα (hn t ht)
    (hy t ht') (hw t ht') (hc t ht) hp
  have hm : 0 ≤ -(β-α)*w t := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (sub_nonneg.mpr hα)) (hn t ht)
  have hq := Real.sqrt_pos_of_pos (hrad t ht')
  refine ⟨_,s,barrier_deriv X Y (hI ht),hs,hp',?_,?_⟩
  · intro hD
    exact mul_nonneg hm ((le_div_iff₀ hq).mp hD |> fun h' => by simpa using h')
  · intro hD
    exact mul_nonpos_of_nonneg_of_nonpos hm ((div_le_iff₀ hq).mp hD |> fun h' => by simpa using h')

/-- Convexity of the difference once the angular bound is known. -/
lemma width_convex {t : ℝ} (hp : 0 < width X Y t)
    (hk : 0 ≤ K) (hw : K ≤ width X Y t) (h : H X Y t ≤ 0)
    (hn : w t ≤ 0) (hl : barrier X Y t ≤ a^2*K^2) :
    0 ≤ 2*(X.K t+(a^2-α*w t)*X.S t)-2*(Y.K t+(a^2-β*w t)*Y.S t) := by
  have h₁ : a^2*K^2 ≤ a^2*(width X Y t)^2 := by gcongr
  have h₂ := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hn h) hp.le
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*width X Y t)
  linarith only [width_identity X Y t,h₁,h₂,hl,sq_nonneg (X.J t-Y.J t)]


/-- The alternatives at the two ends cover a free zero or a Robin
condition. At least one end must furnish a value bound. -/
lemma convex_ceiling {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (df : ∀ t ∈ Ioo l r, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Ioo l r, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt g v t)
    (hl : f l ≤ K ∨ 0 ≤ g l) (hr : f r ≤ K ∨ g r ≤ 0)
    (hend : f l ≤ K ∨ f r ≤ K) :
    ∀ t ∈ Icc l r, f t ≤ K := by
  have hm : MonotoneOn g (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cg
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,_,hd⟩ := dg x hx
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,hp,hd⟩ := dg x hx
      rwa [hd.deriv]
  intro x hx
  by_contra! h
  have hp (h₀ : f l ≤ K) : 0 < g x := by
    have e := h₀.trans_lt h
    have h₁ := hx.1.lt_of_ne (fun he => e.ne (congrArg f he))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h₁
      (cf.mono (Icc_subset_Icc le_rfl hx.2))
      (fun z hz => df z ⟨hz.1,hz.2.trans_le hx.2⟩)
    refine lt_of_lt_of_le ?_ (hm ⟨ht.1.le,ht.2.le.trans hx.2⟩ hx ht.2.le)
    rw [he]
    exact div_pos (sub_pos.mpr e) (sub_pos.mpr h₁)
  have hn (h₀ : f r ≤ K) : g x < 0 := by
    have e := h₀.trans_lt h
    have h₁ := hx.2.lt_of_ne (fun he => e.ne (congrArg f he.symm))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h₁
      (cf.mono (Icc_subset_Icc hx.1 le_rfl))
      (fun z hz => df z ⟨hx.1.trans_lt hz.1,hz.2⟩)
    refine lt_of_le_of_lt (hm hx ⟨hx.1.trans ht.1.le,ht.2.le⟩ ht.1.le) ?_
    rw [he]
    exact div_neg_of_neg_of_pos (sub_neg.mpr e) (sub_pos.mpr h₁)
  rcases hend with he|he
  · rcases hr with e|e
    · exact (hp he).not_ge (hn e).le
    · exact (hp he).not_ge ((hm hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2).trans e)
  · rcases hl with e|e
    · exact (hp e).not_ge (hn he).le
    · exact (hn he).not_ge (e.trans (hm ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1))

/-- On a nonpositive interval a width above the zero threshold is
impossible when the angular and Robin boundary tests hold. -/
theorem width_ceiling (hI : Ioo l r ⊆ inside) (hα : α ≤ β)
    (cj : ContinuousOn X.J (Icc l r)) (ck : ContinuousOn Y.J (Icc l r))
    (hn : ∀ t ∈ Ioo l r, w t ≤ 0) (hy : ∀ t ∈ Icc l r, 0 ≤ Y.S t)
    (hk : 0 < K) (hw : ∀ t ∈ Icc l r, K ≤ width X Y t)
    (hc : ∀ t ∈ Ioo l r, (X.J t)^2 ≤ 4*X.S t*X.K t)
    (hh : ∀ t ∈ Ioo l r, H X Y t ≤ 0)
    (hl : barrier X Y l ≤ a^2*K^2) (hr : barrier X Y r ≤ a^2*K^2)
    (e₀ : width X Y l ≤ K ∨ 0 ≤ X.J l - Y.J l)
    (e₁ : width X Y r ≤ K ∨ X.J r - Y.J r ≤ 0)
    (hend : width X Y l ≤ K ∨ width X Y r ≤ K) :
    ∀ t ∈ Icc l r, width X Y t = K := by
  have hp (t : ℝ) (ht : t ∈ Icc l r) := hk.trans_le (hw t ht)
  have bound := barrier_bound X Y hI hα cj ck hn hy hp hc hl hr
  intro t ht
  apply le_antisymm _ (hw t ht)
  refine convex_ceiling (X.cS.sub Y.cS).continuousOn (cj.sub ck)
    (fun x hx => (X.dS x (hI hx)).sub (Y.dS x (hI hx))) ?_ e₀ e₁ hend t ht
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  exact ⟨_,width_convex X Y (hp x hx') hk.le (hw x hx') (hh x hx) (hn x hx) (bound x hx'),
    (X.dJ x (hI hx)).sub (Y.dJ x (hI hx))⟩

end Spectral.Contrast
