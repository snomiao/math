import Spectral.FreeBalance

/-! The exact range of the periodic gap across zero. Both endpoints of
the path have the same sign masses. The smaller sign moves from the
antipode of the larger one to a disjoint neighboring support. -/
noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Spectral.CrossGap
open Circle

variable {a r P N t : ℝ} {W : Density}

/-- The positive patch test gives positivity of the variational level. -/
theorem level_positive (ha : 0 < a) (hw : ∃ x, 0 < W x) :
    0 < level (kernel a) volume W := by
  letI := open_positive
  let U := {x | 0 < W x}
  have hu : IsOpen U := isOpen_lt continuous_const W.continuous
  obtain ⟨v,_,hz,x,hx,hp⟩ := supported_test a U hu hw
  have hc := continuous_kernel ha
  have h : 0 < test (kernel a) volume W v := by
    have hF : Continuous (fun y => W y*⟪v,kernel a y⟫_ℝ^2) :=
      W.continuous.mul ((continuous_const.inner hc).pow 2)
    apply integral_pos_of_integrable_nonneg_nonzero hF (point_integrable hF) _ (x := x)
    · exact (mul_pos (show 0 < W x from hx) (pow_pos hp 2)).ne'
    intro y
    change 0 ≤ W y*⟪v,kernel a y⟫_ℝ^2
    by_cases hy : y ∈ U
    · exact mul_nonneg (show 0 < W y from hy).le (sq_nonneg _)
    · simp [hz y hy]
  exact pos_of_mul_pos_left (h.trans_le (test_le_level _ _ hc W v)) real_inner_self_nonneg

def firstPositive (a : ℝ) (W : Density) := 1 / level (kernel a) volume W

def cross (a : ℝ) (W : Density) := firstPositive a W + firstPositive a (-W)

theorem first_level (ha : 0 < a) (hw : ∃ x, 0 < W x) :
    IsLeast (classical a W) (firstPositive a W) := by
  rw [spectrum_eq ha]
  exact principal _ _ (continuous_kernel ha) _ (level_positive ha hw)

/-- Continuity on any continuous path staying in the signed class. -/
theorem cross_continuous (ha : 0 < a) {F : ℝ → Density} (hc : Continuous F)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, changes (F u)) :
    ContinuousOn (fun u => cross a (F u)) (Icc (0:ℝ) 1) := by
  have h := level_continuous _ volume (continuous_kernel ha)
  exact (continuousOn_const.div (h.comp hc).continuousOn
    (fun u hu => (level_positive ha (hs u hu).1).ne')).add
    (continuousOn_const.div (h.comp hc.neg).continuousOn
    (fun u hu => (level_positive ha (changes_flip (hs u hu)).1).ne'))

/-- The square of every unit-energy evaluation has the same
modulus bound, including the test attaining a nearby optimum. -/
theorem square_modulus (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (v : Space), ‖v‖ ≤ 1 → ∀ x y : Point, dist x y < δ →
      |⟪v,kernel a x⟫_ℝ^2-⟪v,kernel a y⟫_ℝ^2| < ε := by
  let A := energyBall (kernel a)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp
    (ball_compact _ (continuous_kernel ha))
  let F (p : A × Point) := (p.1.val p.2)^2
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨δ,hd,?_⟩
  intro v hv x y hxy
  let f : Density := ⟨fun z => ⟪v,kernel a z⟫_ℝ,
    continuous_const.inner (continuous_kernel ha)⟩
  let u : A := ⟨f,v,hv,fun _ => rfl⟩
  have h' : dist (u,x) (u,y) < δ := by simpa [Prod.dist_eq] using hxy
  rw [← Real.dist_eq]
  exact h h'

/-- Nearby opposite spikes make the edge on the smaller side
arbitrarily large. The estimate holds for any narrower spikes. -/
theorem close_spikes (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hm : N ≤ P) (ht : 0 < t) :
    ∃ δ > 0, ∀ {r : ℝ} {V W : Density} {x y : Point}, r ≤ δ →
      dist y x < δ → Spike x r 1 V → Spike y r 1 W →
      level (kernel a) volume (N • W + (-P) • V) < 1/t := by
  let ε := 1/(2*t*(P+2*N))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hd,h⟩ := square_modulus ha he
  refine ⟨δ,hd,?_⟩
  intro r V W x y hr hyx hV hW
  obtain ⟨v,hv,e⟩ := level_attained _ volume (continuous_kernel ha) (N • W + (-P) • V)
  let f := fun z => ⟪v,kernel a z⟫_ℝ^2
  have hf : Continuous f := (continuous_const.inner (continuous_kernel ha)).pow 2
  have hx : f x-ε ≤ test (kernel a) volume V v :=
    (hV.average f hf (ε := ε) (fun z hz => h v hv z x (hz.trans_le hr))).1
  have hy : test (kernel a) volume W v ≤ f y+ε :=
    (hW.average f hf (ε := ε) (fun z hz => h v hv z y (hz.trans_le hr))).2
  have hf' : f y-f x < ε := (abs_lt.mp (h v hv y x hyx)).2
  have hb : (P+2*N)*ε < 1/t := by
    unfold ε
    field_simp
    norm_num
  rw [← e,test_lin ha]
  linarith only [hb,mul_le_mul_of_nonneg_right hm (show 0 ≤ f x from sq_nonneg _),
    mul_le_mul_of_nonneg_left hx hp.le,mul_le_mul_of_nonneg_left hy hn.le,
    mul_lt_mul_of_pos_left hf' hn]

/-- Disjointness follows from the metric even at equality of the
two closed support radii. -/
private theorem disjoint_spikes {x y : Point} {V W : Density}
    (hV : Spike x r 1 V) (hW : Spike y r 1 W) (hxy : 2*r ≤ dist x y) (z : Point) :
    V z = 0 ∨ W z = 0 := by
  by_cases h : r ≤ dist z x
  · exact .inl (hV.zero z h)
  have h' := dist_triangle x z y
  rw [dist_comm x z] at h'
  exact .inr (hW.zero z (by linarith))

/-- A positive integral of a continuous function requires a positive site. -/
private theorem from_mass {V : Density} (h : 0 < mass V) : ∃ x, 0 < V x := by
  by_contra! hf
  exact h.not_ge (integral_nonpos hf)

private theorem exact_masses {V W : Density} (hp : 0 < P) (hn : 0 < N)
    (hV : ∀ x, 0 ≤ V x) (hW : ∀ x, 0 ≤ W x)
    (mu : mass V = 1) (nu : mass W = 1) (hz : ∀ x, V x = 0 ∨ W x = 0) :
    let U := P • V + (-N) • W
    changes U ∧ mass U = P-N ∧ variation U = P+N := by
  intro U
  have e (x : Point) : U x = P*V x-N*W x := by
    change P*V x + -N*W x = _
    ring
  obtain ⟨x,hx⟩ := from_mass (V := V) (by rw [mu]; norm_num)
  obtain ⟨y,hy⟩ := from_mass (V := W) (by rw [nu]; norm_num)
  refine ⟨⟨⟨x,?_⟩,⟨y,?_⟩⟩,?_,?_⟩
  · rw [e,(hz x).resolve_left hx.ne',mul_zero,sub_zero]
    exact mul_pos hp hx
  · rw [e,(hz y).resolve_right hy.ne',mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos hn hy)
  · unfold U
    rw [mass_lin,mu,nu]
    ring
  · have absU (z : Point) : |U z| = (P • V+N • W) z := by
      rw [e]
      change _ = P*V z+N*W z
      rcases hz z with h|h
      · rw [h,mul_zero,zero_sub,abs_neg,zero_add,abs_of_nonneg (mul_nonneg hn.le (hW z))]
      · rw [h,mul_zero,sub_zero,add_zero,abs_of_nonneg (mul_nonneg hp.le (hV z))]
    unfold variation
    simp_rw [absU]
    change mass (P • V+N • W) = _
    rw [mass_lin,mu,nu,mul_one,mul_one]

private theorem low_pair (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (ht : sharp a P N < t) :
    ∃ δ > 0, ∀ {r : ℝ} {V W : Density}, r ≤ δ →
      Spike east r 1 V → Spike west r 1 W → changes (P • V + (-N) • W) →
      cross a (P • V + (-N) • W) < t := by
  let b := green a 0*(P-N)
  let d := 1/(4*a^2)*P*N
  change width b d < t at ht
  let ε := (t-width b d)/2
  have he : 0 < ε := half_pos (sub_pos.mpr ht)
  have hxy : |east.val-west.val| = 1/2 := by norm_num [east,west]
  have hyx : |west.val-east.val| = 1/2 := by rw [abs_sub_comm,hxy]
  obtain ⟨r₁,h₁,f⟩ := edge_approx ha hp hn hxy (lt_add_of_pos_right (edge b d) he)
  obtain ⟨r₂,h₂,g⟩ := edge_approx ha hn hp hyx (t := edge (-b) d + ε)
    (by rw [show green a 0*(N-P) = -b by unfold b; ring,
            show 1/(4*a^2)*N*P = d by unfold d; ring]
        exact lt_add_of_pos_right _ he)
  refine ⟨min r₁ r₂,lt_min h₁ h₂,?_⟩
  intro r V W hr hV hW hs
  obtain ⟨z,hz,ez⟩ := f (hr.trans (min_le_left _ _)) hV hW
  obtain ⟨u,hu,eu⟩ := g (hr.trans (min_le_right _ _)) hW hV
  rw [← show -(P • V + (-N) • W) = N • W + (-P) • V by simp] at eu
  rw [cross,(first_level ha hs.1).unique ez,
    (first_level ha (changes_flip hs).1).unique eu]
  unfold ε at hz hu
  linarith only [hz,hu,edge_add b d]

private theorem high_pair (ha : 0 < a) (ht : 0 < t)
    {V W : Density} (hw : changes (P • V+(-N) • W))
    (h : level (kernel a) volume (N • W+(-P) • V) < 1/t) :
    t < cross a (P • V+(-N) • W) := by
  rw [← show -(P • V + (-N) • W) = N • W + (-P) • V by simp] at h
  have h₁ := level_positive ha hw.1
  have h₂ := level_positive ha (changes_flip hw).1
  refine lt_add_of_pos_of_lt (one_div_pos.mpr h₁) ?_
  rw [firstPositive,lt_div_iff₀ h₂,mul_comm]
  exact (lt_div_iff₀ ht).mp h

private theorem path_control {V W Z : Density} {y : Point}
    (hp : 0 < P) (hn : 0 < N)
    (hV : Spike east r 1 V) (hW : Spike west r 1 W) (hZ : Spike y r 1 Z)
    (h₁ : 2*r ≤ dist east west) (h₂ : 2*r ≤ dist east y)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    let U := P • V + (-N) • mix W Z u
    smoothCore U ∧ changes U ∧ mass U = P-N ∧ variation U = P+N := by
  refine ⟨(hV.regular.smul _).add (((hW.regular.smul _).add
    (hZ.regular.smul _)).smul _),?_⟩
  refine exact_masses hp hn hV.nonneg ?_ hV.unit ?_ ?_
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (hW.nonneg x))
      (mul_nonneg hu.1 (hZ.nonneg x))
  · rw [mix,mass_lin,hW.unit,hZ.unit]
    ring
  · intro x
    by_cases hx : V x = 0
    · exact .inl hx
    right
    change (1-u)*W x+u*Z x = 0
    rw [(disjoint_spikes hV hW h₁ x).resolve_left hx,
      (disjoint_spikes hV hZ h₂ x).resolve_left hx]
    ring

/-- A single transfer of the smaller mass suffices to solve the
inverse problem for the gap while preserving both sign masses. -/
theorem realize_ordered (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hm : N ≤ P) (ht : sharp a P N < t) :
    ∃ U, smoothCore U ∧ changes U ∧ mass U = P-N ∧ variation U = P+N ∧ cross a U = t := by
  have ht' := (sharp_mul ha hp hn).1.trans ht
  obtain ⟨δ,hd,h⟩ := low_pair ha hp hn ht
  obtain ⟨ε,he,e⟩ := close_spikes ha hp hn hm ht'
  let d := min (1/4) (ε/2)
  have hdp : 0 < d := lt_min (by norm_num) (half_pos he)
  have hdq : d ≤ 1/4 := min_le_left _ _
  have hde : d < ε := (min_le_right _ _).trans_lt (half_lt_self he)
  let y : Point := ⟨1/4+d,by constructor <;> linarith⟩
  have dy : dist y east = d := by
    change dist (1/4+d) (1/4:ℝ) = d
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hdp]
  let r := min δ (d/2)
  have hr : 0 < r := lt_min hd (half_pos hdp)
  have hr' : r ≤ d/2 := min_le_right _ _
  obtain ⟨V,hV⟩ := spike_exists east (by norm_num [east]) (by norm_num [east]) hr zero_lt_one
  obtain ⟨W,hW⟩ := spike_exists west (by norm_num [west]) (by norm_num [west]) hr zero_lt_one
  obtain ⟨Z,hZ⟩ := spike_exists y (by change 0 < 1/4+d; linarith)
    (by change 1/4+d < 1; linarith) hr zero_lt_one
  let F (u : ℝ) := P • V + (-N) • mix W Z u
  have hc : Continuous F := by unfold F mix; fun_prop
  have whole := path_control hp hn hV hW hZ
    (by rw [antipodes]; linarith) (by rw [dist_comm,dy]; linarith)
  have hs (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : changes (F u) := (whole u hu).2.1
  have left : F 0 = P • V + (-N) • W := by simp [F,mix]
  have right : F 1 = P • V + (-N) • Z := by simp [F,mix]
  have h₀ : cross a (F 0) < t := by
    have hw := hs 0 (left_mem_Icc.mpr zero_le_one)
    rw [left] at hw ⊢
    exact h (min_le_left _ _) hV hW hw
  have h₁ : t < cross a (F 1) := by
    have hw := hs 1 (right_mem_Icc.mpr zero_le_one)
    rw [right] at hw ⊢
    exact high_pair ha ht' hw (e (by linarith) (by rwa [dy]) hV hZ)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc zero_le_one (cross_continuous ha hc hs)
    (show t ∈ Icc (cross a (F 0)) (cross a (F 1)) from ⟨h₀.le,h₁.le⟩)
  obtain ⟨reg,signs,mean,norm⟩ := whole u hu
  exact ⟨F u,reg,signs,mean,norm,eu⟩

theorem realize (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (ht : sharp a P N < t) :
    ∃ U, smoothCore U ∧ changes U ∧ mass U = P-N ∧ variation U = P+N ∧ cross a U = t := by
  rcases le_total N P with h|h
  · exact realize_ordered ha hp hn h ht
  have eq : sharp a N P = sharp a P N := by
    unfold sharp width
    rw [show green a 0*(N-P) = -(green a 0*(P-N)) by ring,neg_sq,
      show 1/(4*a^2)*N*P = 1/(4*a^2)*P*N by ring]
  obtain ⟨U,reg,signs,mean,norm,hU⟩ := realize_ordered ha hn hp h (eq ▸ ht)
  refine ⟨-U,by simpa using reg.smul (-1),changes_flip signs,?_,?_,?_⟩
  · rw [mass_neg,mean]
    ring
  · rw [variation_neg,norm,add_comm]
  · rw [cross,neg_neg,add_comm]
    exact hU

/-- Full range for the classical periodic equation, including
the smooth class and any larger class of continuous densities. -/
theorem fixed_range (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (C : Density → Prop) (hC : ∀ V, smoothCore V → C V) :
    densityGaps a P N C = Ioi (sharp a P N) := by
  ext z
  constructor
  · exact strict_width ha
  · intro h
    obtain ⟨U,reg,signs,mean,norm,hU⟩ := realize ha hp hn (mem_Ioi.mp h)
    exact ⟨U,_,_,hC _ reg,signs,mean,norm,first_level ha signs.1,
      first_level ha (changes_flip signs).1,hU⟩

def sphere (a r : ℝ) (C : Density → Prop) : Set ℝ :=
  {z | ∃ (W : Density) (s t : ℝ), C W ∧ changes W ∧ variation W = r ∧
    IsLeast (classical a W) s ∧ IsLeast (classical a (-W)) t ∧ s+t = z}

/-- Exact variation, with no prescribed mean. Equal sign masses
already realize every admissible gap. -/
theorem sphere_range (ha : 0 < a) (hr : 0 < r)
    (C : Density → Prop) (hC : ∀ V, smoothCore V → C V) :
    sphere a r C = Ioi (8*a/r) := by
  ext z
  constructor
  · rintro ⟨W,s,t,reg,signs,norm,hs,ht,hz⟩
    have hp := mass_positive signs.1
    have hn := mass_positive (changes_flip signs).1
    have h := best_balance ha hp hn (le_of_eq ((variation_split W).trans norm))
    exact h.trans_lt (strict_width (C := C) ha
      ⟨W,s,t,reg,signs,(mass_split W).symm,(variation_split W).symm,hs,ht,hz⟩)
  · intro h
    have hh : 0 < r/2 := by positivity
    rw [← balanced ha hr,← fixed_range ha hh hh C hC] at h
    obtain ⟨W,s,t,reg,signs,_,norm,hs,ht,hz⟩ := h
    exact ⟨W,s,t,reg,signs,norm.trans (add_halves r),hs,ht,hz⟩

theorem smooth_range (ha : 0 < a) (hr : 0 < r) :
    sphere a r smoothPeriodic = Ioi (8*a/r) :=
  sphere_range ha hr _ core_smooth

theorem ball_range (ha : 0 < a) (hr : 0 < r) :
    allGaps (fun a p n => densityGaps a p n smoothPeriodic) a r = Ioi (8*a/r) := by
  ext z
  constructor
  · rintro ⟨p,n,hp,hn,h,hz⟩
    exact (best_balance ha hp hn h).trans_lt (strict_width ha hz)
  · intro h
    have hh : 0 < r/2 := by positivity
    refine ⟨r/2,r/2,hh,hh,(add_halves r).le,?_⟩
    change z ∈ densityGaps a (r/2) (r/2) smoothPeriodic
    rwa [fixed_range ha hh hh _ core_smooth,balanced ha hr]

/-- The signed fraction can be read off from the two expressions
in the comparison, without using a name for the orientation. -/
theorem read_balance (hp : 0 < P) (hn : 0 < N) {g : ℝ} (hg : 0 < g) (a : ℝ) :
    let h := N/(P+N)
    let J := Real.sqrt (g^2*(1-2*h)^2+h*(1-h)/a^2)
    ((J+g*(1-2*h))-(J-g*(1-2*h)))/(2*g) = (P-N)/(P+N) := by
  dsimp only
  have hr : 0 < P+N := by positivity
  field_simp
  ring

/-- Independent transfer calculation for antipodal masses.
The initial data use the units (u, u'/a). -/
def travel (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh (a/2)*v.1+Real.sinh (a/2)*v.2,
   Real.sinh (a/2)*v.1+Real.cosh (a/2)*v.2)

def jump (b : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1,v.2-b*v.1)

def period (a r t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let b := t*r/(2*a)
  jump (-b) (travel a (jump b (travel a v)))

def periodTrace (a r t : ℝ) :=
  (period a r t (1,0)).1+(period a r t (0,1)).2

theorem trace_formula (a r t : ℝ) :
    periodTrace a r t - 2 = Real.sinh (a/2)^2*(4-(t*r/(2*a))^2) := by
  unfold periodTrace period jump travel
  dsimp
  generalize t*r/(2*a) = b
  linarith only [Real.cosh_sq' (a/2)]

theorem trace_roots (ha : 0 < a) (hr : 0 < r) (t : ℝ) :
    periodTrace a r t = 2 ↔ t = 4*a/r ∨ t = -(4*a/r) := by
  have h := Real.sinh_pos_iff.mpr (half_pos ha)
  rw [← sub_eq_zero,trace_formula,mul_eq_zero,or_iff_right (pow_ne_zero 2 h.ne'),
    show 4-(t*r/(2*a))^2 = (2-t*r/(2*a))*(2+t*r/(2*a)) by ring,mul_eq_zero]
  have h₁ : 2-t*r/(2*a) = 0 ↔ t = 4*a/r := by
    field_simp
    constructor <;> intro he <;> linarith only [he]
  have h₂ : 2+t*r/(2*a) = 0 ↔ t = -(4*a/r) := by
    field_simp
    constructor <;> intro he <;> linarith only [he]
  rw [h₁,h₂]

end Spectral.CrossGap
