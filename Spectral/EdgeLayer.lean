import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-parameter dual test for the ratio at a Dirichlet end.
The measure is arbitrary. The last step uses a probability space
for integration over the unit interval. -/

noncomputable section
open MeasureTheory Real

namespace Spectral.EdgeLayer

variable {p q s : ℝ} {D : Type*} [MeasurableSpace D] {μ : Measure D}

/-- Signed pairing estimate including the normalization in the dual test. -/
theorem pair (hp : p.HolderConjugate q) (hs : 0 < s)
    {w z : D → ℝ} (hw : Integrable (fun x => |w x| ^ p) μ)
    (hz : Integrable (fun x => |z x| ^ q) μ)
    (hb : Integrable (fun x => w x*z x) μ)
    (nw : (∫ x, |w x| ^ p ∂μ) ≤ 1)
    (nz : (∫ x, |z x| ^ q ∂μ) ≤ s^q) :
    (∫ x, w x*z x ∂μ) ≤ s := by
  have hq : 0 < s^q := Real.rpow_pos_of_pos hs _
  have h : (∫ x, w x*z x / s ∂μ) ≤
      ∫ x, |w x| ^ p / p + |z x| ^ q / s^q / q ∂μ := by
    apply integral_mono (hb.div_const _) ((hw.div_const _).add ((hz.div_const _).div_const _))
    intro x
    have h := Real.young_inequality (w x) (z x/s) hp
    rw [abs_div,abs_of_pos hs, Real.div_rpow (abs_nonneg _) hs.le, ← mul_div_assoc] at h
    exact h
  have hi := (hz.div_const (s^q)).div_const q
  rw [integral_div,integral_add (hw.div_const _) hi,
    integral_div,integral_div,integral_div] at h
  have hle := add_le_add (div_le_div_of_nonneg_right nw hp.nonneg)
    (div_le_div_of_nonneg_right ((div_le_one hq).mpr nz) hp.symm.nonneg)
  rw [one_div,one_div,hp.inv_add_inv_eq_one] at hle
  exact (div_le_one hs).mp (h.trans hle)

def phi (ξ u v : ℝ) : ℝ := u * Real.sqrt (1-ξ*v^2)

/-- Derivative bound in the trial made from two amplitudes. -/
theorem derivative {ξ v : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hv : v^2 ≤ 1) (u du dv : ℝ) :
    (du*Real.sqrt (1-ξ*v^2)-u*ξ*v*dv/Real.sqrt (1-ξ*v^2))^2 ≤
          du^2 + ξ*u^2*dv^2/(1-ξ) := by
  have h : 1-ξ ≤ 1-ξ*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left hv hξ]
  have hp := sub_pos.mpr hξ1
  have h' := hp.trans_le h
  generalize he : Real.sqrt (1-ξ*v^2) = t
  have ht : 0 < t := by rw [← he]; exact Real.sqrt_pos.mpr h'
  have heq : t^2 = 1-ξ*v^2 := by rw [← he]; exact Real.sq_sqrt h'.le
  refine le_trans ?_ (show du^2 + ξ*u^2*dv^2/(1-ξ*v^2) ≤ _ from
    add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hp h))
  rw [← heq]
  field_simp
  have hpos := mul_nonneg (mul_nonneg hξ (sq_nonneg t)) (sq_nonneg (v*du+u*dv))
  linarith only [hpos, congrArg (fun x => x*(du^2*t^2)) heq,
    congrArg (fun x => x*(ξ*u^2*dv^2)) heq]

theorem residual {ξ r u v : ℝ} (hq : 0 ≤ q)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hr : 0 ≤ r)
    (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    |1-(ξ+r)*v^2-(phi ξ u v)^2| ^ q ≤ (1-u^2)^q + r^q := by
  have h : 0 ≤ 1-ξ*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left hv hξ,hξ1]
  have he : 1-(ξ+r)*v^2-(phi ξ u v)^2 =
      (1-u^2)*(1-ξ*v^2)-r*v^2 := by
    unfold phi
    rw [mul_pow,Real.sq_sqrt h]
    ring
  rw [he]
  have ha : 0 ≤ 1-u^2 := sub_nonneg.mpr hu
  rcases le_total ((1-u^2)*(1-ξ*v^2)-r*v^2) 0 with hl|hl
  · rw [abs_of_nonpos hl]
    refine le_add_of_nonneg_of_le (Real.rpow_nonneg ha _) ?_
    apply Real.rpow_le_rpow (neg_nonneg.mpr hl) _ hq
    linarith only [mul_nonneg ha h,mul_le_mul_of_nonneg_left hv hr]
  · rw [abs_of_nonneg hl]
    refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg hr _)
    apply Real.rpow_le_rpow hl _ hq
    linarith only [mul_nonneg ha (mul_nonneg hξ (sq_nonneg v)),
      mul_nonneg hr (sq_nonneg v)]

/-- Passing from the pairing to the ratio. Here V is the energy of
the negative mode, B the least unit peak energy and A+K*V bounds
the energy of the positive trial. -/
theorem ratio {X Y V B A K c L : ℝ} (hy : 0 < Y)
    (hb : 0 < B) (hv : B ≤ V) (ha : 0 < A) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (hu : L ≤ X*(A+K*V)) (h : c*Y*V ≤ L) :
    c*B/(A+K*B) ≤ X/Y := by
  have hv' := hb.trans_le hv
  have h1 : c*V/(A+K*V) ≤ X/Y := by
    rw [div_le_div_iff₀ (by positivity) hy]
    linarith only [hu,h]
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ c*A by positivity)]

/-- Dirichlet lower bound, with only scalar energy estimates for the
test amplitude u and for the product phi as analytic inputs. The
eigenfunction identity is given at a normalized v, and X need only
majorize the single trial quotient. -/
theorem lower [IsProbabilityMeasure μ] {w u v : D → ℝ}
    {ξ r X Y V B A K : ℝ}
    (hp : p.HolderConjugate q) (hs : 0 < s)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hr : 0 ≤ r)
    (hu : ∀ x, (u x)^2 ≤ 1) (hv : ∀ x, (v x)^2 ≤ 1)
    (hw : Integrable w μ)
    (hi : Integrable (fun x => |w x| ^ p) μ)
    (hneg : Integrable (fun x => w x*(v x)^2) μ)
    (hpos : Integrable (fun x => w x*(phi ξ (u x) (v x))^2) μ)
    (hz : Integrable (fun x => |1-(ξ+r)*(v x)^2-(phi ξ (u x) (v x))^2| ^ q) μ)
    (hf : Integrable (fun x => (1-(u x)^2)^q) μ)
    (mass : ∫ x, w x ∂μ = s)
    (norm : (∫ x, |w x| ^ p ∂μ) ≤ 1)
    (dual : (∫ x, (1-(u x)^2)^q ∂μ) + r^q ≤ s^q)
    (mode : (∫ x, w x*(v x)^2 ∂μ) = -(Y*V))
    (trial : (∫ x, w x*(phi ξ (u x) (v x))^2 ∂μ) ≤ X*(A+K*V))
    (hy : 0 < Y) (hb : 0 < B) (hBV : B ≤ V) (ha : 0 < A) (hk : 0 ≤ K) :
    (ξ+r)*B/(A+K*B) ≤ X/Y := by
  let z := fun x => 1-(ξ+r)*(v x)^2-(phi ξ (u x) (v x))^2
  have hcap : (∫ x, |z x| ^ q ∂μ) ≤ s^q := by
    have he := integral_mono hz (hf.add (integrable_const (r^q)))
      (fun x => residual hp.symm.nonneg hξ hξ1 hr (hu x) (hv x))
    simp only [Pi.add_apply] at he
    rw [integral_add hf (integrable_const _),integral_const] at he
    exact he.trans (by simpa using dual)
  have he : ∀ x, w x*z x = w x - (ξ+r)*(w x*(v x)^2) -
      w x*(phi ξ (u x) (v x))^2 := by
    intro x
    unfold z
    ring
  have it : Integrable (fun x => w x*z x) μ := by
    simp_rw [he]
    exact (hw.sub (hneg.const_mul _)).sub hpos
  have test := pair (z:=z) hp hs hi hz it norm hcap
  simp_rw [he] at test
  have hu' : Integrable (fun x => w x - (ξ+r)*(w x*(v x)^2)) μ :=
    hw.sub (hneg.const_mul _)
  rw [integral_sub hu' hpos,integral_sub hw (hneg.const_mul _),
    integral_const_mul,mass,mode] at test
  exact ratio hy hb hBV ha hk (add_nonneg hξ hr) trial (by linarith only [test])

end Spectral.EdgeLayer
