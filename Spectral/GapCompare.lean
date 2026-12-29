import Spectral.Minmax

/-! Absolute gaps in reciprocal coordinates. F(x,y)=Gxy+y-x
changes sign between the two finite-rank trials. -/
noncomputable section
namespace Spectral.Dirichlet

theorem choose_gap_parameter {G b : ℝ} (hG : 0 < G) (hb : 0 < b) :
    ∃ q : ℝ, 0 < q ∧ q < 1/4 ∧ G*(b*q) < 1 ∧ 16*q^2 < G*(b*q) := by
  have h : 0 < min (1/4) (min (1/(G*b)) (G*b/16)) := by
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨q,hq,hu⟩ := exists_between h
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ (mul_pos hG hb),lt_div_iff₀ (by norm_num : (0:ℝ)<16)]
    at hu
  exact ⟨q,hq,hu.1,by linarith only [hu.2.1],
    by linarith only [mul_lt_mul_of_pos_right hu.2.2 hq]⟩

theorem loss_small {q : ℝ} (h : 0 < q) (hu : q < 1/4) : q^2 < 1/16 := by
  nlinarith

theorem gap_wide {G z δ x y : ℝ} (hG : 0 < G) (hz : 0 < z) (hd : δ < 1/16)
    (h : G*z < 1) (hx : z*(1-3*δ) ≤ x) (hy : y ≤ z*δ) :
    G*x*y+y-x < 0 := by
  have hx' : z/2 ≤ x := by linarith only [hz,hx,mul_lt_mul_of_pos_left hd hz]
  have hx0 : 0 < x := by linarith
  have hy' : G*y < 1/16 := by
    have h₁ : y < z/16 := by linarith only [hy,mul_lt_mul_of_pos_left hd hz]
    linarith only [h,mul_lt_mul_of_pos_left h₁ hG]
  linarith only [mul_lt_mul_of_pos_left hy' hx0,hx',hy,hz,mul_lt_mul_of_pos_left hd hz]

theorem gap_narrow {G z δ x y : ℝ} (hG : 0 < G) (hz : 0 < z) (hd : δ < 1/16)
    (h : 16*δ < G*z) (hx : x ≤ z*(1+δ)) (hl : z*(1-3*δ) ≤ x)
    (hy : z*(1-3*δ) ≤ y) : 0 < G*x*y+y-x := by
  have hx' : z/2 < x := by linarith only [hz,hl,mul_lt_mul_of_pos_left hd hz]
  have hy' : z/2 < y := by linarith only [hz,hy,mul_lt_mul_of_pos_left hd hz]
  have h₁ := mul_lt_mul_of_pos_left
    (mul_lt_mul hx' hy'.le (half_pos hz) ((half_pos hz).trans hx').le) hG
  linarith only [hx,hy,h₁,mul_lt_mul_of_pos_right h hz]

theorem mix_positive {z δ p t x y : ℝ} (hz : 0 < z) (hd : δ < 1/16) (hp : 0 ≤ p)
    (ht : 1/2 ≤ t) (hu : t ≤ 1)
    (hx : z*(1-3*δ)*p ≤ x) (hy : -(z*δ*p) ≤ y) :
    z/4*p ≤ t*x+(1-t)*y := by
  have h₁ : 3/4*z*p ≤ x := by
    linarith only [hx,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.le hz.le) hp,
      mul_nonneg hz.le hp]
  have h₂ : -(z/4*p) ≤ y := by
    linarith only [hy,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.le hz.le) hp,
      mul_nonneg hz.le hp]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hz.le hp)]

end Spectral.Dirichlet
