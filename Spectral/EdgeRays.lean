import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! Recovering an exact pair of levels from a dense set of
directions. F and G are the two reciprocal levels on rays
starting at an interior point. The directions can form an
arbitrary topological space. The hypotheses on the rays and
density are supplied separately in the application. -/

noncomputable section
open Set Filter Topology
namespace Spectral.EdgeRays

variable {D : Type*} [TopologicalSpace D] {F G : D → ℝ → ℝ}

structure Family (F : D → ℝ → ℝ) : Prop where
  continuous : Continuous (fun z : D × ℝ => F z.1 z.2)
  convex : ∀ d, ConvexOn ℝ univ (F d)
  start : ∀ d, F d 0 < 1
  beyond : ∀ d, ∃ t > 0, 1 < F d t

theorem beyond_one (h : Family F) {d : D} {s t : ℝ}
    (hs : 0 < s) (hv : 1 ≤ F d s) (ht : s < t) : 1 < F d t := by
  have a := (h.convex d).strict_mono_of_lt (mem_univ 0) hs ((h.start d).trans_le hv)
  exact hv.trans_lt (a ⟨mem_univ _, mem_Ici.mpr le_rfl⟩ ⟨mem_univ _, mem_Ici.mpr ht.le⟩ ht)

theorem exists_one (h : Family F) (d : D) : ∃ t > 0, F d t = 1 := by
  obtain ⟨x,hx,he⟩ := h.beyond d
  have c : Continuous (F d) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hx.le c.continuousOn
    (show 1 ∈ Icc (F d 0) (F d x) from ⟨(h.start d).le,he.le⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,et⟩
  rintro rfl
  exact (h.start d).ne et

def radius (h : Family F) (d : D) : ℝ := (exists_one h d).choose

theorem radius_spec (h : Family F) (d : D) :
    0 < radius h d ∧ F d (radius h d) = 1 := (exists_one h d).choose_spec

theorem unique_radius (h : Family F) {d : D} {t : ℝ}
    (ht : 0 < t) (he : F d t = 1) : radius h d = t := by
  obtain ⟨hp,eq⟩ := radius_spec h d
  rcases lt_trichotomy (radius h d) t with lt|e|gt
  · exact False.elim ((beyond_one h hp eq.ge lt).ne he.symm)
  · exact e
  · exact False.elim ((beyond_one h ht he.ge gt).ne eq.symm)

theorem below_one (h : Family F) {d : D} {s : ℝ} (hs : 0 < s) :
    F d s < 1 ↔ s < radius h d := by
  obtain ⟨hp,eq⟩ := radius_spec h d
  constructor
  · intro e
    by_contra! g
    rcases g.eq_or_lt with rfl | lt
    · exact e.ne eq
    · exact not_lt_of_ge (beyond_one h hp eq.ge lt).le e
  · intro lt
    by_contra! g
    exact (beyond_one h hs g lt).ne eq.symm

theorem above_one (h : Family F) {d : D} {s : ℝ} (hs : 0 < s) :
    1 < F d s ↔ radius h d < s := by
  obtain ⟨hp,eq⟩ := radius_spec h d
  constructor
  · intro e
    by_contra! g
    rcases g.eq_or_lt with rfl | lt
    · exact e.ne eq.symm
    · exact not_lt_of_ge e.le ((below_one h hs).mpr lt)
  · exact beyond_one h hp eq.ge

theorem continuous_radius (h : Family F) : Continuous (radius h) := by
  have fixed (s : ℝ) : Continuous (fun d => F d s) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro d
  refine tendsto_order.2 ⟨fun x hx => ?_,fun y hy => ?_⟩
  · by_cases xp : 0 < x
    · have e : ∀ᶠ r in 𝓝 d, F r x < 1 :=
        ((fixed x).continuousAt).eventually (Iio_mem_nhds ((below_one h xp).mpr hx))
      exact e.mono fun r hr => (below_one h xp).mp hr
    · exact Eventually.of_forall fun r => lt_of_le_of_lt (not_lt.mp xp) (radius_spec h r).1
  · have yp := (radius_spec h d).1.trans hy
    have e : ∀ᶠ r in 𝓝 d, 1 < F r y :=
      ((fixed y).continuousAt).eventually (Ioi_mem_nhds ((above_one h yp).mpr hy))
    exact e.mono fun r hr => (above_one h yp).mp hr

/-- The bracketing directions need not belong to the dense subset. -/
theorem hit_pair (h : Family F)
    (g : Continuous (fun z : D × ℝ => G z.1 z.2))
    {B : Set D} (hd : Dense B) (hc : IsPreconnected B)
    {a b : D} {x y T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (fx : F a x = 1) (fy : F b y = 1)
    (gx : G a x < T) (gy : T < G b y) :
    ∃ d ∈ B, ∃ t > 0, F d t = 1 ∧ G d t = T := by
  let q (d : D) := G d (radius h d)
  have cq : Continuous q := g.comp (continuous_id.prodMk (continuous_radius h))
  have lo : q a < T := by unfold q; rwa [unique_radius h hx fx]
  have hi : T < q b := by unfold q; rwa [unique_radius h hy fy]
  obtain ⟨l,hl,el⟩ := hd.exists_mem_open (isOpen_lt cq (continuous_const (y := T)))
    ⟨a,lo⟩
  obtain ⟨r,hr,er⟩ := hd.exists_mem_open (isOpen_lt (continuous_const (y := T)) cq)
    ⟨b,hi⟩
  obtain ⟨d,hd',he⟩ := hc.intermediate_value hl hr cq.continuousOn
    (show T ∈ Icc (q l) (q r) from
      ⟨le_of_lt (show q l < T from el),le_of_lt (show T < q r from er)⟩)
  exact ⟨d,hd',radius h d,(radius_spec h d).1,(radius_spec h d).2,he⟩

end Spectral.EdgeRays
