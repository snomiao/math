import Spectral.Crossing

/-! The stronger derivative comparison with a variable ground angle.
At a hypothetical contact P-iD is the reciprocal of p+i(k-λ).
The one-sided second-order test is an input to the contact lemma.
The continuation argument uses ordinary derivatives for a continuous
graph. The manuscript also treats jumps of the graph. -/

noncomputable section
namespace Spectral.AngularSlope
open Set Filter Topology

variable {a T l h P D t : ℝ}

def base (a l h : ℝ) := a^2+l^2-h
def top (a T h : ℝ) := a^2-T*h
def corr (a l h D : ℝ) := 2*l*D+base a l h*D^2

theorem riccati (p k a h l : ℝ) (hk : l < k) :
    let z := k-l
    let b := p^2+z^2
    let dp := a^2+k^2-h-p^2
    let dk := -2*p*k
    let db := 2*p*dp+2*z*dk
    let P := p/b
    let D := z/b
    (dp*b-p*db)/b^2 = 1+corr a l h D-base a l h*P^2 ∧
    (dk*b-z*db)/b^2 = -2*P*(l+base a l h*D) := by
  have pos : 0 < p^2+(k-l)^2 := by have := sub_pos.mpr hk; positivity
  dsimp only [corr,base]
  constructor <;> field_simp <;> ring

theorem contact (ht : 1 < T) (hl : 0 < l) (hd : 0 < D) (hy : 0 ≤ t)
    (first : top a T h*t = base a l h*P)
    (second : base a l h*(1+2*l*D+base a l h*(P^2+D^2)) ≤
      top a T h*(1+top a T h*t^2)) :
    h < 0 ∧ P ≤ T*t ∧ corr a l h D < T-1 := by
  have gap : base a l h*T-top a T h = (T-1)*a^2+T*l^2 := by
    unfold top base
    ring
  have pos : 0 < T := by linarith
  have hp : 0 < base a l h*T-top a T h := by
    rw [gap]
    have := sub_pos.mpr ht
    positivity
  have eq : (l+base a l h*D)^2 ≤ -(T-1)*h := by
    have he : top a T h-base a l h = -(T-1)*h-l^2 := by unfold top base; ring
    linarith only [second,congrArg (· ^ 2) first, he]
  have hn : h < 0 := by
    by_contra! hb
    have h₁ : 0 ≤ (T-1)*h := mul_nonneg (sub_nonneg.mpr ht.le) hb
    have h₀ : h ≤ 0 := le_of_mul_le_mul_left
      (by linarith only [eq,sq_nonneg (l+base a l h*D)] : (T-1)*h ≤ (T-1)*0)
      (sub_pos.mpr ht)
    have hc : 0 < base a l h := by unfold base; nlinarith
    linarith only [h₁,eq,show 0 < (l+base a l h*D)^2 by positivity]
  have hc : 0 < base a l h := by unfold base; nlinarith
  refine ⟨hn,le_of_mul_le_mul_left ?_ hc,lt_of_mul_lt_mul_left ?_ hc.le⟩
  · linarith only [first,mul_nonneg hp.le hy]
  · have id : base a l h+h = a^2+l^2 := by unfold base; ring
    unfold corr
    linarith only [eq,congrArg (· * (T-1)) id,
      mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg a),
      mul_pos pos (sq_pos_of_pos hl)]

theorem decrease (hp : 0 ≤ P) (dh : ℝ) (hdh : 0 ≤ dh) :
    let d := -2*P*(l+base a l h*D)
    2*l*d+2*base a l h*D*d-dh*D^2 ≤ 0 := by
  dsimp only
  linarith only [mul_nonneg hp (sq_nonneg (l+base a l h*D)),mul_nonneg hdh (sq_nonneg D)]

theorem downward (ht : 1 < T) (hs : P = T*t) (he : corr a l h D < T-1) :
    1+corr a l h D-base a l h*P^2-T*(1-top a T h*t^2) < 0 := by
  have hp : 0 < T := by linarith
  have hl : 0 ≤ T*base a l h-top a T h := by
    have := mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg a)
    unfold base top
    linarith only [this,mul_nonneg hp.le (sq_nonneg l)]
  rw [hs]
  linarith only [he,mul_nonneg (mul_nonneg hp.le hl) (sq_nonneg t)]

open SignType
variable {u v : ℝ}

/-- A lower test with nonpositive derivative at every point approached
from the left forces the global comparison. -/
theorem lower_tests {f : ℝ → ℝ} (hu : u < v) (hc : ContinuousOn f (Icc u v))
    (test : ∀ x ∈ Ioc u v, ∃ (g : ℝ → ℝ) (d : ℝ), d ≤ 0 ∧ HasDerivAt g d x ∧
      g x = f x ∧ ∀ t ∈ Icc u x, g t ≤ f t) :
    f v ≤ f u := by
  by_contra! bad
  let c := (f v-f u)/(2*(v-u))
  have hp : 0 < c := div_pos (sub_pos.mpr bad) (by have := sub_pos.mpr hu; positivity)
  have eq : c*(2*(v-u)) = f v-f u := div_mul_cancel₀ _ (by linarith)
  let F := fun y => f y-c*y
  have hF : F u < F v := by unfold F; linarith
  have cc : ContinuousOn F (Icc u v) := hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn ⟨u,left_mem_Icc.mpr hu.le⟩ cc
  have hux := hx.1.lt_of_ne fun e =>
    hF.not_ge (by rw [e]; exact h (show v ∈ Icc u v from right_mem_Icc.mpr hu.le))
  obtain ⟨g,d,hd,dg,hg,hgf⟩ := test x ⟨hux,hx.2⟩
  let G := fun t => g t-c*t-F x
  have dg' : HasDerivAt G (d-c*1) x :=
    (dg.sub ((hasDerivAt_id' x).const_mul c)).sub_const _
  have g₀ : G x = 0 := by simp [G,hg,F]
  have he := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (show deriv G x < 0 by rw [dg'.deriv]; linarith) g₀
  have hs : ∀ᶠ t in 𝓝[<] x, 0 < G t ∧ t ∈ Icc u x := by
    filter_upwards [nhdsWithin_le_nhds he,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_gt_nhds hux)] with t ht (htx : t < x) hut
    exact ⟨sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr htx))),hut.le,htx.le⟩
  obtain ⟨t,hg₁,hmem⟩ := hs.exists
  have h₂ : F t ≤ F x := h (show t ∈ Icc u v from ⟨hmem.1,hmem.2.trans hx.2⟩)
  unfold G F at hg₁
  unfold F at h₂
  linarith only [hgf t hmem,hg₁,h₂]

theorem compare {h D P : ℝ → ℝ}
    (hu : u < v) (hg : MonotoneOn h (Icc u v))
    (cc : ContinuousOn (fun x => corr a l (h x) (D x)) (Icc u v))
    (hp : ∀ x ∈ Ioc u v, 0 ≤ P x)
    (dd : ∀ x ∈ Ioc u v, HasDerivAt D (-2*P x*(l+base a l (h x)*D x)) x) :
    corr a l (h v) (D v) ≤ corr a l (h u) (D u) := by
  apply lower_tests hu cc
  intro x hx
  let d := -2*P x*(l+base a l (h x)*D x)
  refine ⟨fun t => corr a l (h x) (D t),2*l*d+2*base a l (h x)*D x*d,?_,?_,rfl,?_⟩
  · unfold d
    linarith only [mul_nonneg (hp x hx) (sq_nonneg (l+base a l (h x)*D x))]
  · have e := ((dd x hx).const_mul (2*l)).add (((dd x hx).pow 2).const_mul (base a l (h x)))
    unfold corr
    convert e using 1
    dsimp only [d]
    ring
  · intro t ht
    have h₀ := hg (show t ∈ Icc u v from ⟨ht.1,ht.2.trans hx.2⟩)
        (Ioc_subset_Icc_self hx) ht.2
    unfold corr base
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg (D t))]

/-- First exit from the region S ≤ 0, E < s. -/
theorem barrier {s : ℝ} {S E : ℝ → ℝ} (hu : u < v)
    (cs : ContinuousOn S (Icc u v)) (ce : ContinuousOn E (Icc u v))
    (hs : S u ≤ 0) (he : E u < s)
    (down : ∀ x ∈ Icc u v, S x = 0 → E x < s → HasDerivAt S (deriv S x) x ∧ deriv S x < 0)
    (mono : ∀ x ∈ Ioc u v, (∀ t ∈ Ioo u x, S t < 0) → E x ≤ E u) :
    S v < 0 := by
  have reach (x : ℝ) (hx : x ∈ Ioc u v) (bound : ∀ t ∈ Icc u x, E t < s) :
      S x < 0 := by
    by_contra! bad
    have sub : Icc u x ⊆ Icc u v := Icc_subset_Icc_right hx.2
    refine Crossing.no_return hx.1 (cs.mono sub).neg (neg_nonneg.mpr hs)
      (neg_nonpos.mpr bad) ?_
    intro t ht hz
    change -S t = 0 at hz
    obtain ⟨hd,hn⟩ := down t (sub ht) (neg_eq_zero.mp hz) (bound t ht)
    change 0 < deriv (-S) t
    rw [hd.neg.deriv]
    exact neg_pos.mpr hn
  apply reach v (right_mem_Ioc.mpr hu)
  intro t ht
  by_contra! bad
  have closed := ce.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Ici (a := s))
  obtain ⟨x,hx⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isLeast
    ⟨t,ht,bad⟩
  obtain ⟨mem,val⟩ := hx.1
  change s ≤ E x at val
  have hux := mem.1.lt_of_ne (by intro e; rw [← e] at val; exact he.not_ge val)
  apply val.not_gt
  refine lt_of_le_of_lt (mono x ⟨hux,mem.2⟩ ?_) he
  intro y hy
  apply reach y ⟨hy.1,hy.2.le.trans mem.2⟩
  intro z hz
  by_contra! h
  exact (hz.2.trans_lt hy.2).not_ge
    (hx.2 ⟨⟨hz.1,hz.2.trans (hy.2.le.trans mem.2)⟩,h⟩)

/-- Near the endpoint one uses a point where z/p is small. -/
theorem endpoint {z p m b : ℝ} (ht : 0 < T) (hp : 0 < p)
    (hm : (T+b)*p ≤ m) (hz : T*z^2 < b*p^2) :
    0 < p/(p^2+z^2)-T*(1/m) := by
  have hb := pos_of_mul_pos_left
    (lt_of_le_of_lt (mul_nonneg ht.le (sq_nonneg z)) hz) (sq_nonneg p)
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [sub_pos]
  field_simp
  linarith only [hz,mul_le_mul_of_nonneg_left hm hp.le]

/-- Rule out the first contact given the Riccati equations on an
interval and the monotone graph implication on its interior. -/
theorem exclude {X Y h D : ℝ → ℝ}
    (hu : u < v) (ht : 1 < T)
    (cs : ContinuousOn (fun x => X x-T*Y x) (Icc u v))
    (ce : ContinuousOn (fun x => corr a l (h x) (D x)) (Icc u v))
    (start : X u ≤ T*Y u) (first : corr a l (h u) (D u) < T-1)
    (hp : ∀ x ∈ Ioc u v, 0 ≤ X x)
    (dd : ∀ x ∈ Ioc u v, HasDerivAt D (-2*X x*(l+base a l (h x)*D x)) x)
    (dx : ∀ x ∈ Icc u v, HasDerivAt X
      (1+corr a l (h x) (D x)-base a l (h x)*X x^2) x)
    (dt : ∀ x ∈ Icc u v, HasDerivAt Y (1-top a T (h x)*Y x^2) x)
    (mono : ∀ x ∈ Ioc u v, (∀ z ∈ Ioo u x, X z < T*Y z) → MonotoneOn h (Icc u x))
    (finish : T*Y v ≤ X v) : False := by
  apply (sub_nonneg.mpr finish).not_gt
  apply barrier hu cs ce (sub_nonpos.mpr start) first
  · intro x hx he hl
    have d := (dx x hx).sub ((dt x hx).const_mul T)
    change HasDerivAt (fun y => X y-T*Y y) _ x at d
    rw [d.deriv]
    exact ⟨d,downward ht (sub_eq_zero.mp he) hl⟩
  · intro x hx hn
    exact compare hx.1 (mono x hx fun y hy => sub_neg.mp (hn y hy))
      (ce.mono (Icc_subset_Icc_right hx.2))
      (fun z hz => hp z ⟨hz.1,hz.2.trans hx.2⟩)
      (fun z hz => dd z ⟨hz.1,hz.2.trans hx.2⟩)

end Spectral.AngularSlope
