import Spectral.Density

/-! A strict level-one comparison at any budget above the sharp phase.
The test vector is explicit and will be kept fixed through smoothing. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Circle

theorem phase_abs {a : ℝ} (ha : 0 < a) (s : ℝ) : |s| ≤ phase a s := by
  unfold phase
  split_ifs with h
  · exact (radius_data (show 0 < 1/(4*a^2) by positivity) h).1.le
  · have hg := (green_min ha 0).1.trans_le (green_min ha 0).2
    have hs : 0 ≤ s := le_of_not_gt fun hs =>
      h ((mul_neg_of_pos_of_neg hg hs).trans zero_lt_one)
    exact (abs_of_nonneg hs).le

theorem phase_score {a s P N : ℝ} (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hm : P-N=s) (hr : phase a s < P+N) :
    1 < score (green a 0) (green a (1/2)) P N := by
  have hd : 0 < 1/(4*a^2) := by positivity
  unfold score
  rw [green_det ha,hm]
  unfold phase at hr
  split_ifs at hr with h
  · have hv := (radius_data hd h).2
    have hl : 0 ≤ radius (green a 0) (1/(4*a^2)) s := Real.sqrt_nonneg _
    have hdiff := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr hl (by decide : 2 ≠ 0)) hd
    have e : (P+N)^2 = s^2+4*P*N := by rw [← hm]; ring
    rw [e] at hdiff
    linarith only [hv,hdiff]
  · linarith [mul_pos (mul_pos hd hp) hn]

theorem pair_witness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {g d P N : ℝ} (hg : 0 < g) (hD : 0 < g^2-d^2) (hn : 0 < N)
    (hx : ⟪x,x⟫_ℝ = g) (hy : ⟪y,y⟫_ℝ = g) (hxy : ⟪x,y⟫_ℝ = d)
    (h : 1 < score g d P N) :
    ∃ u : H, ⟪u,u⟫_ℝ < pair x y P N u := by
  let v := (1+N*g) • x - (N*d) • y
  let b := g+N*(g^2-d^2)
  have hb : 0 < b := by unfold b; positivity
  have vy : ⟪v,y⟫_ℝ = d := by
    simp only [v,inner_sub_left,real_inner_smul_left,hxy,hy]
    ring
  have vx : ⟪v,x⟫_ℝ = b := by
    simp only [v,inner_sub_left,real_inner_smul_left,real_inner_comm x y,hxy,hx,b]
    ring
  have he : ⟪v,v⟫_ℝ = (1+N*g)*b-N*d^2 := by
    change ⟪v,(1+N*g) • x - (N*d) • y⟫_ℝ = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,vx,vy]
    ring
  have h₁ : 1+N*g < P*b := by
    unfold score at h
    unfold b
    linarith only [h]
  refine ⟨v,?_⟩
  unfold pair
  rw [he,vx,vy]
  linarith only [mul_lt_mul_of_pos_right h₁ hb]

def east : Point := ⟨1/4,by constructor <;> norm_num⟩
def west : Point := ⟨3/4,by constructor <;> norm_num⟩

theorem antipodes : dist east west = 1/2 := by
  rw [Subtype.dist_eq,Real.dist_eq]
  norm_num [east,west]

theorem upper_data {a s R : ℝ} (ha : 0 < a) (hs : s < a^2) (hr : phase a s < R) :
    ∃ P N p n : ℝ, 0 < P ∧ 0 < N ∧ 0 < p ∧ 0 < n ∧ p < a^2 ∧
      P-N = s ∧ p-n = s ∧ P+N = R ∧ p+n ≤ R ∧
      ∃ u : Space, ⟪u,u⟫_ℝ < pair (kernel a east) (kernel a west) P N u := by
  let P := (R+s)/2
  let N := (R-s)/2
  have h := abs_lt.mp ((phase_abs ha s).trans_lt hr)
  have hp : 0 < P := by unfold P; linarith
  have hn : 0 < N := by unfold N; linarith
  have h₁ : P-N = s := by unfold P N; ring
  have h₂ : P+N = R := by unfold P N; ring
  let p := (max s 0 + min P (a^2))/2
  have hp₁ : max s 0 < min P (a^2) :=
    lt_min (max_lt (by linarith) hp) (max_lt hs (sq_pos_of_pos ha))
  have hp₂ : max s 0 < p := by unfold p; linarith
  have hp₃ : p < min P (a^2) := by unfold p; linarith
  refine ⟨P,N,p,p-s,hp,hn,(max_lt_iff.mp hp₂).2,sub_pos.mpr (max_lt_iff.mp hp₂).1,
    (lt_min_iff.mp hp₃).2,h₁,by ring,h₂,by linarith [(lt_min_iff.mp hp₃).1],?_⟩
  have hxy : ⟪kernel a east,kernel a west⟫_ℝ = green a (1/2) := by
    rw [kernel_inner ha]
    norm_num [east,west]
  exact pair_witness _ _ ((green_min ha 0).1.trans_le (green_min ha 0).2)
    (by rw [green_det ha]; positivity) hn (kernel_diag ha east) (kernel_diag ha west) hxy
    (phase_score ha hp hn h₁ (by rwa [h₂]))

end Spectral.Circle
