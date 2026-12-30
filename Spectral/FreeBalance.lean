import Spectral.CrossDensity

/-! The unrestricted sign balance on a variation ball. -/
noncomputable section
namespace Spectral.CrossGap
open Circle

variable {a r P N : ℝ}

lemma sharp_mul (ha : 0 < a) (hp : 0 < P) (hn : 0 < N) :
    0 < sharp a P N ∧ (4*a)^2 ≤ (sharp a P N)^2 * (P*N) := by
  let b := green a 0*(P-N)
  let d := (1/(4*a^2))*P*N
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 < b^2+4*d := by positivity
  change 0 < Real.sqrt (b^2+4*d)/d ∧
    (4*a)^2 ≤ (Real.sqrt (b^2+4*d)/d)^2 * (P*N)
  constructor
  · positivity
  rw [div_pow, Real.sq_sqrt hr.le]
  calc
    _ = (4*d)/d^2 * (P*N) := by unfold d; field_simp
    _ ≤ _ := by gcongr; linarith only [sq_nonneg b]

/-- A near-minimal gap controls the imbalance in the sign masses.
The formula still holds if the variation budget has slack. -/
theorem imbalance (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hr : P+N ≤ r) {G : ℝ} (hg : sharp a P N ≤ G) :
    (8*a)^2 + (G*(P-N))^2 ≤ (G*r)^2 := by
  obtain ⟨hs,hsq⟩ := sharp_mul ha hp hn
  have lower : (4*a)^2 ≤ G^2*(P*N) := by
    refine hsq.trans ?_
    gcongr
  calc
    _ ≤ (G*(P+N))^2 := by linarith only [lower]
    _ ≤ _ := by have := hs.trans_le hg; gcongr

lemma best_balance (ha : 0 < a) (hp : 0 < P) (hn : 0 < N)
    (hr : P+N ≤ r) : 8*a/r ≤ sharp a P N := by
  have hd := imbalance ha hp hn hr (le_refl _)
  have hG := (sharp_mul ha hp hn).1
  have h : 0 < r := (add_pos hp hn).trans_le hr
  rw [div_le_iff₀ h]
  nlinarith only [hd,sq_nonneg (sharp a P N*(P-N)),mul_pos hG h,ha]

lemma balanced (ha : 0 < a) (hr : 0 < r) : sharp a (r/2) (r/2) = 8*a/r := by
  unfold sharp width
  rw [sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    show 4*(1/(4*a^2)*(r/2)*(r/2)) = (r/(2*a))^2 by field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- Optimize simultaneously over both masses. -/
def allGaps (F : ℝ → ℝ → ℝ → Set ℝ) (a r : ℝ) : Set ℝ :=
  {z | ∃ p n : ℝ, 0 < p ∧ 0 < n ∧ p+n ≤ r ∧ z ∈ F a p n}

theorem all_measures (ha : 0 < a) (hr : 0 < r) :
    IsLeast (allGaps gaps a r) (8*a/r) := by
  have hh : 0 < r/2 := by positivity
  constructor
  · exact ⟨r/2,r/2,hh,hh,by linarith,balanced ha hr ▸ (minimum ha hh hh).1⟩
  · rintro _ ⟨p,n,hp,hn,h,hz⟩
    exact (best_balance ha hp hn h).trans ((minimum ha hp hn).2 hz)

theorem all_smooth (ha : 0 < a) (hr : 0 < r) :
    let S := allGaps (fun a p n => densityGaps a p n smoothPeriodic) a r
    IsGLB S (8*a/r) ∧ 8*a/r ∉ S := by
  intro S
  have hs : ∀ z ∈ S, 8*a/r < z := by
    rintro z ⟨p,n,hp,hn,h,hz⟩
    exact (best_balance ha hp hn h).trans_lt (strict_width ha hz)
  refine ⟨⟨fun _ h => (hs _ h).le,?_⟩,fun h => (hs _ h).false⟩
  intro y hy
  rw [← balanced ha hr]
  have hh : 0 < r/2 := by positivity
  apply (smooth_gap ha hh hh).1.2
  intro z hz
  exact hy (show z ∈ S from ⟨r/2,r/2,hh,hh,by linarith,hz⟩)

end Spectral.CrossGap
