import Spectral.RobinPair

/-! Peak estimates and ordering of occupied gaps for the Robin problem.
All slopes are measured in the direction towards the indicated peak.
V is the modulus of v, so the comparison ordinate is V / sqrt T. -/

noncomputable section
namespace Spectral.RobinChain

/-- At a largest interior peak, failure of the strict slope bound
forces H ≤ 0. The two incident traces may differ. -/
theorem largest_inside {m U V s p q r t : ℝ} (hm : 0 < m) (hs : 0 < s)
    (hp : 0 < p) (hr : 0 < r) (hU : p+r=m*U) (hV : q+t=s^2*m*V)
    (h1 : q^2 ≤ (s*p)^2) (h2 : t^2 ≤ (s*r)^2) :
    s*V ≤ U := by
  have hq : q ≤ s*p := by nlinarith only [h1,mul_pos hs hp]
  have ht : t ≤ s*r := by nlinarith only [h2,mul_pos hs hr]
  apply le_of_mul_le_mul_left _ (mul_pos hs hm)
  linarith only [hq,ht,hV,congrArg (fun x => s*x) hU]

theorem largest_end {U V s p q e : ℝ} (hu : 0 < U)
    (hv : 0 < V) (hs : 1 < s) (hp : 0 < p) (he : 0 ≤ e)
    (jump : q*U=s^2*V*p+(s^2-1)*e*V*U)
    (h : q^2 ≤ (s*p)^2) :
    s*V ≤ U := by
  have h0 : 0 < s*p := mul_pos (by linarith) hp
  have hq : q ≤ s*p := by nlinarith only [h,h0]
  have he' : 0 ≤ (s^2-1)*e*V*U :=
    mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith) he) hv.le) hu.le
  apply le_of_mul_le_mul_left _ h0
  linarith only [he',jump,mul_le_mul_of_nonneg_right hq hu.le]

/-- Common negative contact rules out the preceding alternative.
Here a2 denotes the square of the background parameter. -/
theorem largest_strict {U V T M a2 J : ℝ} (ht : 1 < T)
    (ha : 0 < a2) (hm : -1 < M)
    (peak : V^2-U^2=M) (H : T*V^2 ≤ U^2)
    (contact : a2*(1+1/T) < J) :
    0 < J+a2*(V^2/T-U^2) := by
  have ht0 : 0 < T := by linarith
  have h : U^2-V^2/T ≤ -M*(1+1/T) := by
    apply le_of_mul_le_mul_left _ ht0
    field_simp
    linarith only [congrArg (fun x => x*(T+1)) peak, H]
  have hp := mul_lt_mul_of_pos_right (by linarith : -M < 1)
    (by positivity : 0 < 1+1/T)
  linarith only [contact,mul_lt_mul_of_pos_left (h.trans_lt hp) ha]

/-- The last possible H ≥ 0 minimum cannot lead to a strict peak.
p,r are the incoming and outgoing ground derivatives at that minimum,
q,t the corresponding upper derivatives. -/
theorem last_minimum {U V s p q r t P Q : ℝ}
    (hu : 0 < U) (hs : 0 < s) (hq : 0 < q) (ht : 0 < t) (hQ : 0 < Q)
    (hm : V*q ≤ U*p) (hH : U ≤ s*V)
    (conserved : q^2-(s*p)^2 = t^2-(s*r)^2) (up : p ≤ r)
    (free : r*Q ≤ P*t) (peak : (s*P)^2 < Q^2) : False := by
  have h1 : q ≤ s*p := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [mul_le_mul_of_nonneg_right hH hq.le, mul_le_mul_of_nonneg_left hm hs.le]
  have hp : 0 < p := pos_of_mul_pos_right (hq.trans_le h1) hs.le
  have h2 : t ≤ s*r := by
    nlinarith only [conserved,pow_le_pow_left₀ hq.le h1 2, mul_pos hs (hp.trans_le up)]
  have h3 : Q ≤ s*P := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_right h2 hQ.le, mul_le_mul_of_nonneg_left free hs.le]
  exact peak.not_ge (pow_le_pow_left₀ hQ.le h3 2)

/-- The empty side cannot reach a deeper minimum. Given the
squared-slope comparison, the effective Robin coefficient on the
occupied side is nonnegative. -/
theorem occupied_side {p r B E v U H : ℝ}
    (hh : 0 < H) (hu : 0 < U) (hv : 0 < v)
    (jump : 0 < p+r) (floor : p^2 ≤ r^2)
    (left : H*p = U*(B-v*E)) (right : H*r = U*(B+v*E)) :
    0 ≤ E := by
  have h : p ≤ r := by
    by_contra! h
    linarith only [floor,mul_pos jump (sub_pos.mpr h)]
  apply nonneg_of_mul_nonneg_right _ (mul_pos hu hv)
  linarith only [left,right,mul_le_mul_of_nonneg_left h hh.le]

/-- The two inverse ratios of each pair sum to at least two. -/
private theorem two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ x/y + y/x := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

theorem empty_sum {a b c d T S C L R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (ht : 1 < T) (hs : 0 < S)
    (short : C*(T-1) < S*(1+T))
    (left : (L+C)*(T-1) = S*(b/a+T*(d/c)))
    (right : (R+C)*(T-1) = S*(a/b+T*(c/d))) :
    0 < L+R := by
  have h1 := mul_le_mul_of_nonneg_left (two ha hb) hs.le
  have h2 := mul_le_mul_of_nonneg_left (two hc hd) (mul_pos hs (by linarith : 0 < T)).le
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr ht.le)
  linarith only [left,right,short,h1,h2]

/-- Matching at a peak cancels the two effective coefficients. Hence
no empty gap can be between two occupied gaps, for any index. -/
theorem consecutive (O : ℕ → Prop) (L R : ℕ → ℝ) {n : ℕ}
    (contact : ∀ j < n, O j → 0 ≤ L j ∧ 0 ≤ R j)
    (free : ∀ j < n, ¬ O j → 0 < L j+R j)
    (join : ∀ j, j+1 < n → R j+L (j+1)=0)
    {i j k : ℕ} (hi : O i) (hk : O k) (hij : i ≤ j) (hjk : j ≤ k)
    (hn : k < n) : O j := by
  have forward (l : ℕ) (hil : i ≤ l) (hl : l < n) : 0 ≤ R l := by
    induction l, hil using Nat.le_induction with
    | base => exact (contact i hl hi).2
    | succ l _ ih =>
      by_cases h : O (l+1)
      · exact (contact _ hl h).2
      · linarith only [free _ hl h,join l hl,ih (by omega)]
  by_contra ne
  obtain he|he := hij.eq_or_lt
  · exact ne (he ▸ hi)
  have start : 0 < R j := by
    have f := forward (j-1) (by omega) (by omega)
    have g := join (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at g
    linarith only [g,f,free j (by omega) ne]
  have through (l : ℕ) (hjl : j ≤ l) (hl : l < n) : ¬O l ∧ 0 < R l := by
    induction l, hjl using Nat.le_induction with
    | base => exact ⟨ne,start⟩
    | succ l _ ih =>
      have h0 := (ih (by omega)).2
      have h1 : ¬O (l+1) := fun h => by linarith only [join l hl,h0,(contact _ hl h).1]
      exact ⟨h1,by linarith only [join l hl,h0,free _ hl h1]⟩
  exact (through k hjk hn).1 hk

end Spectral.RobinChain
