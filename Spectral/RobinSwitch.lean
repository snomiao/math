import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Combining spectral support tests with a compact graph of optimizers.
The graph is recorded in the plane of mass parameter and positive ratio.
The interval exclusions are separate validated calculations. -/

noncomputable section
open Set
namespace Spectral.RobinSwitch

/-- The ratio gap in a compact graph forces two different optimal
ratios at an interior parameter, irrespective of local stationarity. -/
theorem coexist (G : Set (ℝ × ℝ)) {a b u v : ℝ} (hab : a < b) (huv : u < v)
    (compact : IsCompact G)
    (solved : ∀ r ∈ Icc a b, ∃ t, (r,t) ∈ G)
    (left : ∀ t, (a,t) ∈ G → v < t)
    (right : ∀ t, (b,t) ∈ G → t < u)
    (excluded : ∀ r ∈ Icc a b, ∀ t ∈ Icc u v, (r,t) ∉ G) :
    ∃ r ∈ Ioo a b, ∃ t s, (r,t) ∈ G ∧ (r,s) ∈ G ∧ t < u ∧ v < s := by
  let L := Prod.fst '' (G ∩ {x | x.2 ≤ u})
  let R := Prod.fst '' (G ∩ {x | v ≤ x.2})
  have cl : IsClosed L := ((compact.inter_right
    (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
  have cr : IsClosed R := ((compact.inter_right
    (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
  have cover : Icc a b ⊆ L ∪ R := by
    intro r hr
    obtain ⟨t,ht⟩ := solved r hr
    by_cases h : t ≤ u
    · exact Or.inl ⟨(r,t), ⟨ht,h⟩, rfl⟩
    have k : v < t := lt_of_not_ge fun hv => excluded r hr t ⟨le_of_not_ge h,hv⟩ ht
    exact Or.inr ⟨(r,t), ⟨ht,k.le⟩, rfl⟩
  obtain ⟨t,ht⟩ := solved a (left_mem_Icc.mpr hab.le)
  obtain ⟨s,hs⟩ := solved b (right_mem_Icc.mpr hab.le)
  have hit := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := a) (b := b))
    L R cl cr cover ⟨b, right_mem_Icc.mpr hab.le, (b,s), ⟨hs, (right s hs).le⟩, rfl⟩
    ⟨a, left_mem_Icc.mpr hab.le, (a,t), ⟨ht, (left t ht).le⟩, rfl⟩
  obtain ⟨r,hr,⟨⟨x,i⟩,⟨hi,hu⟩,hx⟩,⟨⟨y,j⟩,⟨hj,hv⟩,hy⟩⟩ := hit
  change x = r at hx
  change y = r at hy
  subst x
  subst y
  change i ≤ u at hu
  change v ≤ j at hv
  refine ⟨r,⟨?_,?_⟩,i,j,hi,hj,?_,?_⟩
  · exact hr.1.lt_of_ne (by
      intro e
      subst r
      exact (left i hi).not_ge (hu.trans huv.le))
  · exact hr.2.lt_of_ne (by
      intro e
      subst r
      exact (right j hj).not_ge (huv.le.trans hv))
  · exact hu.lt_of_ne fun e => excluded r hr i ⟨e.ge,e.le.trans huv.le⟩ hi
  · exact hv.lt_of_ne fun e => excluded r hr j ⟨huv.le.trans e.le,e.ge⟩ hj

theorem support_box {M r ρ α lo t L g : ℝ}
    (hα : 0 < α) (ht : 1 < lo) (bt : lo ≤ t)
    (hr : ρ ≤ r) (hc : 0 < M+r)
    (support : L ≤ α*(M+ρ))
    (strict : g < (lo-1)*L/(M+r)) : g < α*(t-1) := by
  refine strict.trans_le ((div_le_iff₀ hc).mpr ?_)
  have h1 := support.trans (mul_le_mul_of_nonneg_left (show M+ρ ≤ M+r by linarith) hα.le)
  calc
    _ ≤ (lo-1)*(α*(M+r)) :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.le)
    _ ≤ (t-1)*(α*(M+r)) :=
        mul_le_mul_of_nonneg_right (by linarith : lo-1 ≤ t-1) (mul_pos hα hc).le
    _ = _ := by ring

theorem scaled_upper {l r ρ G : ℝ} (hl : l ≤ ρ) (hr : ρ ≤ r)
    (hp : r < 1) (hg : 0 ≤ G) :
    0 < (1-ρ)/(1-l) ∧ (1-ρ)/(1-l) ≤ 1 ∧
    (1-ρ)/(1-l)*(1-l) = 1-ρ ∧
    G / ((1-ρ)/(1-l)) ≤ G*(1-l)/(1-r) := by
  have h1 := sub_pos.mpr (hl.trans_lt (hr.trans_lt hp))
  have h2 := sub_pos.mpr (hr.trans_lt hp)
  refine ⟨div_pos h2 h1, (div_le_one h1).mpr (by linarith),
    div_mul_cancel₀ _ h1.ne', ?_⟩
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hg h1.le)
    (sub_pos.mpr hp) (by linarith)

theorem normalize {ρ : ℝ} (h : 9/100 < ρ) (k : ρ < 11/100) :
    89/111 < (1-ρ)/(1+ρ) ∧ (1-ρ)/(1+ρ) < 91/109 := by
  have h0 : 0 < 1+ρ := by linarith
  rw [lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith

/-- Chord bound for the contact integrand. The inequality for z
is concavity of D on an elementary interval. -/
theorem contact_chord {x y z u v w t η : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ η)
    (ht : 0 ≤ t) (h1 : t ≤ 1) (hz : t*x+(1-t)*y ≤ z)
    (hu : u^2 = x*(x+η)) (hv : v^2 = y*(y+η))
    (hw : w^2 = z*(z+η)) (hp : 0 ≤ w) :
    t*u+(1-t)*v ≤ w := by
  have h2 : 2*u*v ≤ 2*x*y+η*(x+y) := by
    have diff : 0 ≤ (2*x*y+η*(x+y))^2 - (2*u*v)^2 := by
      rw [mul_pow, mul_pow, hu, hv]
      convert sq_nonneg (η*(x-y)) using 1
      ring
    have hpos : 0 ≤ 2*x*y+η*(x+y) := by positivity
    nlinarith only [diff,hpos]
  let q := t*x+(1-t)*y
  have hm : 0 ≤ 1-t := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  have h3 : (t*u+(1-t)*v)^2 ≤ q*(q+η) := by
    unfold q
    linarith only [congrArg (fun a => a*t^2) hu, congrArg (fun a => a*(1-t)^2) hv,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg ht hm)]
  have h4 := h3.trans (mul_le_mul hz (by linarith : q+η ≤ z+η)
    (add_nonneg hq he) (hq.trans hz))
  rw [← hw] at h4
  nlinarith only [hp,h4]

end Spectral.RobinSwitch
