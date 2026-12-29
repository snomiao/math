import Spectral.Balance
import Spectral.Localization

/-! Exact control of both masses along paths. The middle parts of
the two trials will have disjoint supports, and their end corrections
have the same signs. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace Spectral.Dirichlet
open Circle

def quarter : Point := ⟨1/4,by constructor <;> norm_num⟩
def middle : Point := ⟨1/2,by constructor <;> norm_num⟩
def lastQuarter : Point := ⟨3/4,by constructor <;> norm_num⟩

theorem first_half : quarter < middle := by
  change (1:ℝ)/4 < 1/2
  norm_num

theorem second_half : middle < lastQuarter := by
  change (1:ℝ)/2 < 3/4
  norm_num

structure EndSigns (l r : Point) (W : Density) : Prop where
  left : ∀ x, x ≤ quarter → 0 ≤ W x
  right : ∀ x, lastQuarter ≤ x → W x ≤ 0
  middle_zero : ∀ x, quarter < x → x < lastQuarter → x ≤ l ∨ r ≤ x → W x = 0

def aligned (U V : Density) := ∀ x, (0 ≤ U x ∧ 0 ≤ V x) ∨ (U x ≤ 0 ∧ V x ≤ 0)

theorem compatible {V W : Density} (hv : EndSigns quarter middle V)
    (hw : EndSigns middle lastQuarter W) : aligned V W := by
  intro x
  rcases le_or_gt x quarter with h|h
  · exact .inl ⟨hv.left x h,hw.left x h⟩
  rcases le_or_gt lastQuarter x with h'|h'
  · exact .inr ⟨hv.right x h',hw.right x h'⟩
  rcases le_total x middle with e|e
  · rw [hw.middle_zero x h h' (.inl e)]
    rcases le_total 0 (V x) with a|a
    · exact .inl ⟨a,le_rfl⟩
    · exact .inr ⟨a,le_rfl⟩
  · rw [hv.middle_zero x h h' (.inr e)]
    rcases le_total 0 (W x) with a|a
    · exact .inl ⟨le_rfl,a⟩
    · exact .inr ⟨le_rfl,a⟩

theorem variation_eq (U V : Density) (s t : ℝ)
    (h : ∀ x, |s*U x+t*V x| = |s| * |U x| + |t| * |V x|) :
    variation (s • U + t • V) = |s| * variation U + |t| * variation V := by
  change (∫ x, |s*U x+t*V x|) = _
  simp_rw [h]
  rw [integral_add (point_integrable (by fun_prop)) (point_integrable (by fun_prop)),
    integral_const_mul,integral_const_mul]
  rfl

theorem variation_disjoint (U V : Density) (s t : ℝ)
    (h : ∀ x, U x = 0 ∨ V x = 0) :
    variation (s • U + t • V) = |s| * variation U + |t| * variation V := by
  apply variation_eq
  intro x
  rcases h x with h|h <;> simp [h,abs_mul]

theorem path_cost {V W : Density} {s R t : ℝ} (hs : aligned V W)
    (hv : mass V = s) (hw : mass W = s) (hV : variation V = R) (hW : variation W = R)
    (ht : t ∈ Icc (0:ℝ) 1) : mass (mix V W t) = s ∧ variation (mix V W t) = R := by
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · rw [mix,mass_lin,hv,hw]
    ring
  · have e : variation (mix V W t) = |1-t| * variation V + |t| * variation W := by
      apply variation_eq
      intro x
      rw [abs_of_nonneg ht',abs_of_nonneg ht.1]
      rcases hs x with h|h
      · rw [abs_of_nonneg (add_nonneg (mul_nonneg ht' h.1) (mul_nonneg ht.1 h.2)),
          abs_of_nonneg h.1,abs_of_nonneg h.2]
      · rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht' h.1)
          (mul_nonpos_of_nonneg_of_nonpos ht.1 h.2)),abs_of_nonpos h.1,abs_of_nonpos h.2]
        ring
    rw [e,hV,hW,abs_of_nonneg ht',abs_of_nonneg ht.1]
    ring

theorem abs_mass (V : Density) : |mass V| ≤ variation V := abs_integral_le_integral_abs

theorem both_signs {V : Density} (h : |mass V| < variation V) : changes V := by
  constructor
  · by_contra! hn
    have e : variation V = -mass V := by
      unfold mass variation
      simp_rw [abs_of_nonpos (hn _),integral_neg]
    exact (neg_le_abs (mass V)).not_gt (e ▸ h)
  · by_contra! hp
    rw [variation_of_nonneg hp] at h
    exact (le_abs_self _).not_gt h

end Spectral.Dirichlet
