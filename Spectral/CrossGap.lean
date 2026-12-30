import Spectral.Camassa

/-! Simultaneous periodic bounds at the two edges of the gap containing
zero. The masses P and N are unscaled and strictly positive. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.CrossGap

def edge (b d : ℝ) : ℝ := (Real.sqrt (b^2+4*d)-b)/(2*d)
def width (b d : ℝ) : ℝ := Real.sqrt (b^2+4*d)/d

lemma edge_data {d : ℝ} (hd : 0 < d) (b : ℝ) :
    0 < edge b d ∧ b * edge b d + d * edge b d ^ 2 = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ b^2+4*d by positivity)
  have hp := Real.sqrt_nonneg (b^2+4*d)
  have ht : b < Real.sqrt (b^2+4*d) := by nlinarith
  unfold edge
  refine ⟨div_pos (sub_pos.mpr ht) (by positivity),?_⟩
  field_simp
  linarith only [hs]

lemma edge_add (b d : ℝ) : edge b d + edge (-b) d = width b d := by
  unfold edge width
  rw [neg_sq]
  ring

lemma edge_sign {d t b : ℝ} (hd : 0 < d) (ht : 0 < t) :
    0 < b + d * (t + edge b d) := by
  obtain ⟨h,e⟩ := edge_data hd b
  apply pos_of_mul_pos_left _ h.le
  linarith only [e,mul_pos (mul_pos hd ht) h]

lemma edge_le {d t b : ℝ} (hd : 0 < d) (ht : 0 < t)
    (h : 1 ≤ b*t+d*t^2) : edge b d ≤ t := by
  apply le_of_mul_le_mul_right _ (edge_sign (b := b) hd ht)
  linarith only [h,(edge_data hd b).2]

lemma edge_lt {d t b : ℝ} (hd : 0 < d) (ht : 0 < t)
    (h : 1 < b*t+d*t^2) : edge b d < t := by
  apply lt_of_mul_lt_mul_right _ (edge_sign (b := b) hd ht).le
  linarith only [h,(edge_data hd b).2]

/-- The fixed norm and the fraction of the negative mass fix the mean.
Swapping the signs complements the fraction. -/
theorem balance {P N : ℝ} (hp : 0 < P) (hn : 0 < N) :
    let r := P+N
    let h := N/r
    0 < h ∧ h < 1 ∧ P-N = r*(1-2*h) ∧ P/r = 1-h ∧ P*N = r^2*h*(1-h) := by
  dsimp only
  have hr : 0 < P+N := by positivity
  refine ⟨by positivity,(div_lt_one hr).mpr (by linarith),?_,?_,?_⟩ <;> field_simp <;> ring

open Circle

def sharp (a P N : ℝ) := width (green a 0*(P-N)) ((1/(4*a^2))*P*N)

/-- The two probability measures must be the same in the two spectral
tests, with the roles of the Jordan parts reversed. -/
def gaps (a P N : ℝ) : Set ℝ :=
  {z | ∃ (μ ν : Measure Point) (t u : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    0 < t ∧ 0 < u ∧ dominant (weight (kernel a) (t*P) (t*N) μ ν) ∧
    dominant (weight (kernel a) (u*N) (u*P) ν μ) ∧ t+u = z}

variable {a P N t : ℝ}

lemma at_least (ha : 0 < a) (hp : 0 < P) (hn : 0 < N) (ht : 0 < t)
    {μ ν : Measure Point} (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (h : dominant (weight (kernel a) (t*P) (t*N) μ ν)) :
    edge (green a 0*(P-N)) ((1/(4*a^2))*P*N) ≤ t := by
  have hb : measureBudget (kernel a) (t*P-t*N) (t*P+t*N) :=
    ⟨_,_,μ,ν,hμ,hν,mul_pos ht hp,mul_pos ht hn,rfl,rfl,h⟩
  obtain ⟨p,n,F,hp',hn',e₁,e₂,⟨_,v,hv,hf⟩,dom⟩ :=
    measure_to_budget _ (continuous_kernel ha) hb
  have ep : p = t*P := by linarith only [e₁,e₂]
  have en : n = t*N := by linarith only [e₁,e₂]
  obtain ⟨x,y,xy⟩ := dom v
  have hmin := green_min ha 0
  have e := two_point_bound (kernel a x) (kernel a y) (kernel_diag ha x) (kernel_diag ha y)
    (kernel_inner ha x y) (hmin.1.trans_le hmin.2) hp'.le hn'.le v hv (hf.trans_le xy)
  have hs : 0 ≤ green a |x.val-y.val|^2 - green a (1/2)^2 := by
    nlinarith [(green_min ha |x.val-y.val|).2,hmin.1]
  have hb' : 1 ≤ score (green a 0) (green a (1/2)) p n := by
    unfold score at *
    linarith only [e,mul_nonneg (mul_nonneg hs hp'.le) hn'.le]
  rw [score,ep,en,green_det ha] at hb'
  apply edge_le (by positivity) ht
  linarith only [hb']

lemma at_poles (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    {x y : Point} (hxy : |x.val-y.val| = 1/2) :
    let t := edge (green a 0*(P-N)) ((1/(4*a^2))*P*N)
    dominant (weight (kernel a) (t*P) (t*N) (Measure.dirac x) (Measure.dirac y)) := by
  intro t
  have hd : 0 < 1/(4*a^2)*P*N := by positivity
  obtain ⟨ht,he⟩ := edge_data hd (green a 0*(P-N))
  change green a 0*(P-N)*t + 1/(4*a^2)*P*N*t^2 = 1 at he
  have hw : weight (kernel a) (t*P) (t*N) (Measure.dirac x) (Measure.dirac y) =
      pair (kernel a x) (kernel a y) (t*P) (t*N) := by
    funext v
    simp [weight,pair]
  rw [hw]
  have hmin := green_min ha 0
  refine two_point_sharp _ _ (kernel_diag ha x) (kernel_diag ha y)
    ((kernel_inner ha x y).trans (congrArg (green a) hxy))
    (hmin.1.trans_le hmin.2) (mul_pos ht hp) (mul_pos ht hn).le ?_
  rw [score,green_det ha]
  linarith only [he]

theorem minimum (ha : 0 < a) (hp : 0 < P) (hn : 0 < N) :
    IsLeast (gaps a P N) (sharp a P N) := by
  let b := green a 0*(P-N)
  let d := (1/(4*a^2))*P*N
  have hd : 0 < d := by unfold d; positivity
  have eb : green a 0*(N-P) = -b := by unfold b; ring
  have ed : (1/(4*a^2))*N*P = d := by unfold d; ring
  change IsLeast _ (width b d)
  rw [← edge_add]
  constructor
  · let x : Point := ⟨0,by simp⟩
    let y : Point := ⟨1/2,by constructor <;> norm_num⟩
    have hxy : |x.val-y.val| = 1/2 := by norm_num [x,y]
    refine ⟨Measure.dirac x,Measure.dirac y,_,_,inferInstance,inferInstance,
      (edge_data hd b).1,(edge_data hd (-b)).1,at_poles ha hp hn hxy,?_,rfl⟩
    rw [← eb,← ed]
    exact at_poles ha hn hp (by rw [abs_sub_comm,hxy])
  · rintro _ ⟨μ,ν,t,u,hμ,hν,ht,hu,ht',hu',rfl⟩
    refine add_le_add (at_least ha hp hn ht hμ hν ht') ?_
    rw [← eb,← ed]
    exact at_least ha hn hp hu hν hμ hu'

end Spectral.CrossGap
