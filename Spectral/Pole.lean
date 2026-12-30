import Spectral.CapPhase

/-! Comparison by dilation for the half-line pole profile. We work
with any strictly increasing flux. Only its composite with the slope
needs to be differentiable. Existence and the endpoint expansions of the solution are analytic inputs. -/
noncomputable section
open Filter Set Topology Real
namespace Spectral.Pole

/-- A strict flux inequality rules out tangency even at a zero slope. -/
theorem no_touch {f g p q G : ℝ → ℝ} {a b x : ℝ} (hx : 0 < x)
    (order : StrictMono G)
    (df : ∀ t, 0 < t → HasDerivAt f (p t) t)
    (dg : ∀ t, 0 < t → HasDerivAt g (q t) t)
    (fp : HasDerivAt (G ∘ p) a x) (gq : HasDerivAt (G ∘ q) b x)
    (less : a < b) (low : ∀ᶠ t in 𝓝 x, g t ≤ f t) (eq : f x = g x) : False := by
  let h := fun t => f t-g t
  let H := fun t => G (p t)-G (q t)
  have minH : IsLocalMin h x := by
    change ∀ᶠ t in 𝓝 x, h x ≤ h t
    filter_upwards [low] with t ht
    simpa [h,eq] using sub_nonneg.mpr ht
  have hd (t) (ht : 0 < t) : HasDerivAt h (p t-q t) t :=
    (df t ht).sub (dg t ht)
  have slope := sub_eq_zero.mp (minH.hasDerivAt_eq_zero (hd x hx))
  have h₀ : H x = 0 := by simp [H,slope]
  have h' : HasDerivAt H (a-b) x := fp.sub gq
  have dec : ∀ᶠ t in 𝓝[>] (0:ℝ), H (x+t) < 0 := by
    filter_upwards [h'.tendsto_slope_zero_right.eventually
        (gt_mem_nhds (sub_neg.mpr less)), self_mem_nhdsWithin] with t hs ht
    change 0 < t at ht
    change t⁻¹ • (H (x+t)-H x) < 0 at hs
    rw [smul_eq_mul,h₀,sub_zero,inv_mul_lt_iff₀ ht,mul_zero] at hs
    exact hs
  obtain ⟨r,hr,dr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp dec
  change 0 < r at hr
  obtain ⟨y,⟨hy,yr⟩,gy⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show x < x+r by linarith))).and
      (low.filter_mono nhdsWithin_le_nhds)).exists
  have hc : ContinuousOn h (Icc x y) := fun t ht =>
    (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope h (fun t => p t-q t) hy hc
    (fun t h => hd t (hx.trans h.1))
  have z : H (x+(t-x)) < 0 := dr (show t-x ∈ Ioo 0 r by
    constructor <;> linarith only [ht.1,ht.2,yr])
  rw [add_sub_cancel] at z
  have z' : p t < q t := order.lt_iff_lt.mp (sub_neg.mp z)
  have hv : 0 ≤ h y-h x := by unfold h; linarith only [eq,gy]
  exact (not_lt.mpr (div_nonneg hv (sub_nonneg.mpr hy.le)))
    (ht' ▸ sub_neg.mpr z')

/-- Right side of the divergence-form equation. -/
def force (γ t u : ℝ) : ℝ :=
  2*γ*(t*u^(-γ-1) - u^(-2*γ-1))

/-- The strict comparison sign for r u(t/r). -/
theorem dilate_force {γ r t u : ℝ} (hg : 0 < γ) (le : γ ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hu : 0 < u) :
    force γ (t/r) u * (1/r) < force γ t (r*u) := by
  have h : 0 < r := by linarith
  have v : 0 < u^(-2*γ-1) := by positivity
  have b : 1/r^2 ≤ r^(-γ-1) := by
    rw [one_div, ← Real.rpow_natCast r 2, ← Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_le hr.le (by norm_num; linarith)
  have c : r^(-2*γ-1) < 1/r := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  unfold force
  rw [Real.mul_rpow h.le hu.le,Real.mul_rpow h.le hu.le,mul_assoc (2*γ)]
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 2*γ)
  have br : 1/r^2 = r⁻¹*r⁻¹ := by field_simp
  rw [br] at b
  rw [one_div] at c
  rw [sub_mul,div_eq_mul_inv,one_div]
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ t*u^(-γ-1)),
    mul_lt_mul_of_pos_right c v]

/-- On a finite rectangle of scales and times, an ordering at
the two time ends and the largest scale propagates to every scale,
provided no local tangency from above is possible. -/
theorem slide {s R a b : ℝ} {h : ℝ → ℝ → ℝ}
    (le : s ≤ R)
    (hc : ∀ r ∈ Icc s R, ∀ t ∈ Icc a b,
      ContinuousAt (fun p : ℝ × ℝ => h p.1 p.2) (r,t))
    (ends : ∀ r ∈ Icc s R, 0 < h r a ∧ 0 < h r b)
    (top : ∀ t ∈ Icc a b, 0 < h R t)
    (strict : ∀ r ∈ Icc s R, ∀ t ∈ Ioo a b,
      (∀ᶠ y in 𝓝 t, 0 ≤ h r y) → h r t ≠ 0) :
    ∀ t ∈ Icc a b, 0 < h s t := by
  intro t ht
  by_contra! bad
  let box := (Icc s R) ×ˢ (Icc a b)
  let K := {p ∈ box | h p.1 p.2 ≤ 0}
  have ne : K.Nonempty := ⟨(s,t),⟨⟨le_rfl,le⟩,ht⟩,bad⟩
  have cb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have cc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) box :=
    fun p hp => (hc p.1 hp.1 p.2 hp.2).continuousWithinAt
  have ck : IsCompact K :=
    cb.of_isClosed_subset (cb.isClosed.isClosed_le cc continuousOn_const)
      (fun _ hp => hp.1)
  obtain ⟨⟨r,x⟩,⟨⟨hr,hx⟩,hx'⟩,hm⟩ := ck.exists_isMaxOn ne
    (continuous_fst.continuousOn : ContinuousOn Prod.fst K)
  change r ∈ Icc s R at hr
  change x ∈ Icc a b at hx
  change h r x ≤ 0 at hx'
  have hr' : r < R := lt_of_le_of_ne hr.2 (fun e => (top x hx).not_ge (e ▸ hx'))
  have pos (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ h r y := by
    by_contra! neg
    have ct : ContinuousAt (fun u => h u y) r :=
      (hc r hr y hy).comp (f := fun u : ℝ => (u,y))
        (continuousAt_id.prodMk continuousAt_const)
    have ev : ∀ᶠ u in 𝓝 r, h u y < 0 :=
      ct.eventually_lt continuousAt_const neg
    obtain ⟨u,hu,hu'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr')).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
    have inc : (u,y) ∈ K := ⟨⟨⟨hr.1.trans hu.1.le,hu.2.le⟩,hy⟩,hu'.le⟩
    exact hu.1.not_ge (hm inc)
  have ax : a < x := lt_of_le_of_ne hx.1 (fun e => (ends r hr).1.not_ge (e.symm ▸ hx'))
  have xb : x < b := lt_of_le_of_ne hx.2 (fun e => (ends r hr).2.not_ge (e ▸ hx'))
  apply strict r hr x ⟨ax,xb⟩ _ (le_antisymm hx' (pos x hx))
  filter_upwards [Icc_mem_nhds ax xb] with y hy
  exact pos y hy

/-- The endpoint comparison is uniform above a fixed scale.
The two endpoints can have different expansion orders. -/
theorem power_test {s r d x u v L : ℝ} (hs : 1 < s) (hr : s ≤ r)
    (hd : d < 1) (hx : 0 < x) (hu : 0 < u)
    (low : L < s^(1-d)*(u/(x/r)^d)) (high : v/x^d < L) :
    v < r*u := by
  have h : 0 < s := by linarith
  have rp := h.trans_le hr
  have cmp := (high.trans low).trans_le
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h.le hr (sub_nonneg.mpr hd.le))
      (show 0 ≤ u/(x/r)^d by positivity))
  rw [Real.rpow_sub rp,Real.rpow_one,Real.div_rpow hx.le rp.le] at cmp
  have tr : 0 < x^d := by positivity
  have rr : 0 < r^d := by positivity
  field_simp at cmp
  linarith only [cmp]

theorem near {u v : ℝ → ℝ} {d C s : ℝ}
    (hs : 1 < s) (hc : 0 < C) (hd : d < 1)
    (pos : ∀ t, 0 < t → 0 < u t)
    (left : Tendsto (fun t => u t/t^d) (𝓝[>] 0) (𝓝 C))
    (right : Tendsto (fun t => v t/t^d) (𝓝[>] 0) (𝓝 C)) :
    ∀ᶠ t in 𝓝[>] 0, ∀ r ≥ s, v t < r*u (t/r) := by
  have h : 0 < s := by linarith
  obtain ⟨L,cl,lc⟩ := exists_between (lt_mul_of_one_lt_left hc
    (Real.one_lt_rpow hs (sub_pos.mpr hd)))
  obtain ⟨δ,hδ,bound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((left.const_mul (s^(1-d))).eventually_const_lt lc)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from hδ),
    right.eventually_lt_const cl] with t ht hv
  intro r hr
  have tr := div_pos ht.1 (h.trans_le hr)
  have td : t/r < δ := (div_le_self ht.1.le (hs.le.trans hr)).trans_lt ht.2
  exact power_test hs hr hd ht.1 (pos _ tr) (bound (show t/r ∈ Ioo 0 δ from ⟨tr,td⟩)) hv

/-- At the origin a power less than one gives unbounded slope
of the chord from the origin. -/
theorem chords {u : ℝ → ℝ} {d C : ℝ} (hc : 0 < C) (hd : d < 1)
    (h : Tendsto (fun t => u t/t^d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t => u t/t) (𝓝[>] 0) atTop := by
  have k := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine (h.pos_mul_atTop hc k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change u t / t^d * (t⁻¹)^(1-d) = u t/t
  rw [Real.inv_rpow ht.le,Real.rpow_sub ht,Real.rpow_one]
  have h' : 0 < t^d := by positivity
  field_simp

theorem lower_chord {u : ℝ → ℝ}
    (pos : ∀ t, 0 < t → 0 < u t)
    (cu : ∀ t, 0 < t → ContinuousAt u t)
    (large : Tendsto (fun t => u t/t) (𝓝[>] 0) atTop)
    (R : ℝ) : ∃ c > 0, ∀ x, 0 < x → x ≤ R → c ≤ u x/x := by
  obtain ⟨a,ha,lo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (large.eventually (eventually_gt_atTop 1))
  change 0 < a at ha
  have cp : ContinuousOn (fun x => u x / x) (Icc a (max a R)) := by
    intro x hx
    have xp := ha.trans_le hx.1
    exact ((cu x xp).div continuousAt_id xp.ne').continuousWithinAt
  obtain ⟨b,hb,low⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_max_left a R)) cp
  have bp := ha.trans_le hb.1
  refine ⟨min 1 (u b/b),lt_min zero_lt_one (div_pos (pos b bp) bp),?_⟩
  intro x hx xR
  rcases lt_or_ge x a with xh|xh
  · exact (min_le_left _ _).trans
      (show 1 < u x/x from lo (show x ∈ Ioo 0 a from ⟨hx,xh⟩)).le
  exact (min_le_right _ _).trans (low ⟨xh,xR.trans (le_max_right a R)⟩)

theorem far {u v : ℝ → ℝ} {k s : ℝ} (hs : 1 < s) (hk : k < 1)
    (pos : ∀ t, 0 < t → 0 < u t)
    (cu : ∀ t, 0 < t → ContinuousAt u t)
    (large : Tendsto (fun t => u t/t) (𝓝[>] 0) atTop)
    (left : Tendsto (fun t => u t/t^k) atTop (𝓝 1))
    (right : Tendsto (fun t => v t/t^k) atTop (𝓝 1)) :
    ∀ᶠ t in atTop, ∀ r ≥ s, v t < r*u (t/r) := by
  obtain ⟨L,cl,lc⟩ := exists_between (lt_mul_of_one_lt_left zero_lt_one
    (Real.one_lt_rpow hs (sub_pos.mpr hk)))
  obtain ⟨R,bound⟩ := eventually_atTop.1
    ((left.const_mul (s^(1-k))).eventually_const_lt lc)
  obtain ⟨c,hc,cmp⟩ := lower_chord pos cu large R
  have van : Tendsto (fun t => v t/t) atTop (𝓝 0) := by
    have hu := right.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hk))
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.rpow_neg ht.le,Real.rpow_sub ht,Real.rpow_one]
    have tk : 0 < t^k := by positivity
    field_simp
  filter_upwards [eventually_gt_atTop 0,right.eventually_lt_const cl,
    van.eventually_lt_const hc] with t ht hv hsmall
  intro r hr
  have rp : 0 < r := by linarith
  have tr := div_pos ht rp
  rcases le_total R (t/r) with h|h
  · exact power_test hs hr hk ht (pos _ tr) (bound (t/r) h) hv
  have less := hsmall.trans_le (cmp (t/r) tr h)
  field_simp at less
  linarith only [less]

/-- An ordered pair with v below every dilation of u above
scale 1 satisfies v ≤ u by passage to the limit in the scale. -/
theorem limit {u v : ℝ → ℝ} (cu : ∀ t, 0 < t → ContinuousAt u t)
    (le : ∀ r, 1 < r → ∀ t, 0 < t → v t < r*u (t/r)) :
    ∀ t, 0 < t → v t ≤ u t := by
  intro t ht
  have ct : ContinuousAt (fun r : ℝ => r*u (t/r)) 1 := by
    have z : ContinuousAt u (t/(1:ℝ)) := by simpa using cu t ht
    exact continuousAt_id.mul (z.comp (continuousAt_const.div continuousAt_id one_ne_zero))
  have cmp : ∀ᶠ r in 𝓝[>] (1:ℝ), v t ≤ r*u (t/r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (le r hr t ht).le
  simpa using ge_of_tendsto (ct.tendsto.mono_left nhdsWithin_le_nhds) cmp

/-- Solutions on the open half-line. The exponents at zero and
infinity are denoted by d and k. -/
structure Solution (G : ℝ → ℝ) (γ d k C : ℝ) (u p : ℝ → ℝ) : Prop where
  positive : ∀ t, 0 < t → 0 < u t
  slope : ∀ t, 0 < t → HasDerivAt u (p t) t
  flux : ∀ t, 0 < t → HasDerivAt (G ∘ p) (force γ t (u t)) t
  origin : Tendsto (fun t => u t/t^d) (𝓝[>] 0) (𝓝 C)
  tail : Tendsto (fun t => u t/t^k) atTop (𝓝 1)

variable {G : ℝ → ℝ} {γ d k C : ℝ} {u p v q : ℝ → ℝ}

theorem Solution.tangent (U : Solution G γ d k C u p) (V : Solution G γ d k C v q)
    (order : StrictMono G) (hg : 0 < γ) (le : γ ≤ 1)
    {r t : ℝ} (hr : 1 < r) (ht : 0 < t)
    (above : ∀ᶠ y in 𝓝 t, 0 ≤ r*u (y/r)-v y) :
    r*u (t/r)-v t ≠ 0 := by
  have h : 0 < r := by linarith
  have df (x : ℝ) (hx : 0 < x) : HasDerivAt (fun s => r*u (s/r)) (p (x/r)) x := by
    have e := ((U.slope _ (div_pos hx h)).comp x ((hasDerivAt_id' x).div_const r)).const_mul r
    convert e using 1
    field_simp
  have dg : HasDerivAt (G ∘ (fun x => p (x/r)))
      (force γ (t/r) (u (t/r)) * (1/r)) t :=
    (U.flux _ (div_pos ht h)).comp (h := fun x : ℝ => x/r) t ((hasDerivAt_id' t).div_const r)
  intro eq
  have less := dilate_force hg le hr ht (U.positive _ (div_pos ht h))
  rw [sub_eq_zero.mp eq] at less
  apply no_touch ht order df V.slope dg (V.flux _ ht) less _ (sub_eq_zero.mp eq)
  exact above.mono (fun _ hy => sub_nonneg.mp hy)

/-- Sliding comparison from a tangency test and two endpoint powers.
The values need only be continuous away from zero. -/
theorem compare_general {u v : ℝ → ℝ} {d k C : ℝ}
    (hd : d < 1) (hk : k < 1) (hc : 0 < C)
    (pos : ∀ t, 0 < t → 0 < u t)
    (cu : ∀ t, 0 < t → ContinuousAt u t) (cv : ∀ t, 0 < t → ContinuousAt v t)
    (u₀ : Tendsto (fun t => u t/t^d) (𝓝[>] 0) (𝓝 C))
    (v₀ : Tendsto (fun t => v t/t^d) (𝓝[>] 0) (𝓝 C))
    (u₁ : Tendsto (fun t => u t/t^k) atTop (𝓝 1))
    (v₁ : Tendsto (fun t => v t/t^k) atTop (𝓝 1))
    (strict : ∀ {r t : ℝ}, 1 < r → 0 < t →
       (∀ᶠ y in 𝓝 t, 0 ≤ r*u (y/r)-v y) → r*u (t/r)-v t ≠ 0) :
    ∀ t, 0 < t → v t ≤ u t := by
  apply limit cu
  intro s hs t ht
  have sp : 0 < s := by linarith
  obtain ⟨a,ha,⟨ap,at'⟩⟩ := ((near hs hc hd pos u₀ v₀).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht))).exists
  obtain ⟨b,hb,tb⟩ := ((far hs hk pos cu
    (chords hc hd u₀) u₁ v₁).and (eventually_gt_atTop t)).exists
  have ab := at'.trans tb
  have cp : ContinuousOn (fun x => v x / x) (Icc a b) := by
    intro x hx
    have xp := ap.trans_le hx.1
    exact ((cv x xp).div continuousAt_id xp.ne').continuousWithinAt
  obtain ⟨c,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) cp
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((chords hc hd u₀).eventually (eventually_gt_atTop (v c/c)))
  change 0 < δ at hδ
  obtain ⟨R,hR⟩ := exists_gt (max s (b/δ))
  have rs := (le_max_left s (b/δ)).trans_lt hR
  have rb := (le_max_right s (b/δ)).trans_lt hR
  have rp := sp.trans rs
  have top (x : ℝ) (hx : x ∈ Icc a b) : 0 < R*u (x/R)-v x := by
    have xp := ap.trans_le hx.1
    have small : x/R ∈ Ioo 0 δ := by
      refine ⟨div_pos xp rp,(div_lt_iff₀ rp).mpr ?_⟩
      linarith only [hx.2,(div_lt_iff₀ hδ).mp rb]
    have cmp : v x/x < u (x/R)/(x/R) :=
      lt_of_le_of_lt (hmax hx) (hsmall small)
    field_simp at cmp
    linarith only [cmp]
  apply sub_pos.mp
  refine slide (h := fun r x => r*u (x/r)-v x) rs.le ?_ ?_ top ?_ t ⟨at'.le,tb.le⟩
  · intro r hr x hx
    have rr := sp.trans_le hr.1
    have xp := ap.trans_le hx.1
    have div : ContinuousAt (fun p : ℝ × ℝ => p.2/p.1) (r,x) :=
      continuousAt_snd.div continuousAt_fst rr.ne'
    have cx : ContinuousAt (fun p : ℝ × ℝ => u (p.2/p.1)) (r,x) :=
      (cu _ (div_pos xp rr)).comp
        (f := fun p : ℝ × ℝ => p.2/p.1) div
    have cv : ContinuousAt (fun p : ℝ × ℝ => v p.2) (r,x) :=
      (cv x xp).comp (f := Prod.snd) continuousAt_snd
    exact (continuousAt_fst.mul cx).sub cv
  · exact fun r hr => ⟨sub_pos.mpr (ha r hr.1),sub_pos.mpr (hb r hr.1)⟩
  exact fun r hr x hx => strict (hs.trans_le hr.1) (ap.trans hx.1)

theorem Solution.compare (U : Solution G γ d k C u p) (V : Solution G γ d k C v q)
    (order : StrictMono G) (hg : 0 < γ) (le : γ ≤ 1)
    (hd : d < 1) (hk : k < 1) (hc : 0 < C) :
    ∀ t, 0 < t → v t ≤ u t :=
  compare_general hd hk hc U.positive (fun t ht => (U.slope t ht).continuousAt)
    (fun t ht => (V.slope t ht).continuousAt) U.origin V.origin U.tail V.tail
    (fun hr ht => U.tangent V order hg le hr ht)

/-- Comparison in both directions. No initial slope at zero is needed. -/
theorem unique (U : Solution G γ d k C u p) (V : Solution G γ d k C v q)
    (order : StrictMono G) (hg : 0 < γ) (le : γ ≤ 1)
    (hd : d < 1) (hk : k < 1) (hc : 0 < C) : EqOn u v (Ioi 0) :=
  fun t ht => le_antisymm (V.compare U order hg le hd hk hc t ht)
    (U.compare V order hg le hd hk hc t ht)

/-- Scalar flux, including the value at the origin for 1 < e < 2. -/
def flux (e t : ℝ) : ℝ := e * |t|^(e-2) * t

theorem flux_nonneg {e t : ℝ} (he : 1 < e) (ht : 0 ≤ t) :
    flux e t = e*t^(e-1) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp [flux,Real.zero_rpow (sub_pos.mpr he).ne']
  unfold flux
  rw [abs_of_pos ht,mul_assoc,← Real.rpow_add_one ht.ne']
  ring_nf

theorem flux_increasing {e : ℝ} (he : 1 < e) : StrictMono (flux e) := by
  have ep : 0 < e := by linarith
  have inc (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : flux e a < flux e b := by
    rw [flux_nonneg he ha,flux_nonneg he (ha.trans hab.le)]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab (sub_pos.mpr he)) ep
  have neg (a : ℝ) : flux e (-a) = -flux e a := by simp [flux]
  intro a b h
  rcases le_total 0 a with ha|ha
  · exact inc a b ha h
  rcases le_or_gt b 0 with hb|h0
  · have t := inc (-b) (-a) (neg_nonneg.mpr hb) (neg_lt_neg h)
    rwa [neg,neg,neg_lt_neg_iff] at t
  have non : flux e a ≤ flux e 0 := by
    rcases ha.eq_or_lt with hz|hz
    · rw [hz]
    have t := inc 0 (-a) le_rfl (neg_pos.mpr hz)
    rw [neg,show flux e 0 = 0 by simp [flux]] at t
    rw [show flux e 0 = 0 by simp [flux]]
    linarith
  exact non.trans_lt (inc 0 b le_rfl h0)

/-- Uniqueness at a fixed exponent, using the actual endpoint
powers. Here C is the common positive coefficient at zero. -/
theorem profile_unique {e m : ℝ} (he : 1 < e) (hm : m = 3-2/e) (hc : 0 < C)
    (U : Solution (flux e) (1/m) (m/3) (-m) C u p)
    (V : Solution (flux e) (1/m) (m/3) (-m) C v q) :
    EqOn u v (Ioi 0) := by
  have ep : 0 < e := by linarith
  have ml : 1 < m := by
    have lt : 2/e < 2 := (div_lt_iff₀ ep).mpr (by linarith)
    linarith
  have mu : m < 3 := by linarith only [hm,show 0 < 2/e by positivity]
  have mp : 0 < m := by linarith
  exact unique U V (flux_increasing he) (by positivity)
    (by rw [div_le_iff₀ mp]; linarith) (by linarith) (by linarith) hc

/-- Recover the universal full-line factor from equality of the
two spectral costs, after cubing. The variables are the two
universal costs to the power 3/4. -/
theorem full_line {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (scale : 16*(2*a)^4 = (2*a+b)^4) : b = 2*a := by
  have eq : (4*a)^4 = (2*a+b)^4 := by linarith only [scale]
  have h : 4*a = 2*a+b := by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) eq.le)
      (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) eq.ge)
  linarith only [h]

end Spectral.Pole
