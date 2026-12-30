import Spectral.Pruefer

/-! Exact sign at the exceptional fourth periodic index. The six
field elements computed by Fourier elimination are inputs. -/
noncomputable section
namespace Spectral.ModeSix

def X (w : ℝ) := 4*(-746957/665640-35753/266256*w)
def Y (w : ℝ) := 4*(11817/14792+165/7396*w)
def Z (w : ℝ) := 4*(-158891/2795688-151897/5591376*w)
def d₁ (w : ℝ) := (634332603667+64313340511*w)/5907688128
def d₃ (w : ℝ) := -118026376567/13784605632-22982215969/41353816896*w
def e₁ (w : ℝ) := -270701/22188-6531/7396*w

def R (w : ℝ) := (Y w-2*X w)/(Y w-2*Z w)
def S (w : ℝ) := 2*(1+R w)

def answer (w : ℝ) :=
  (d₁ w+d₃ w*R w-2*(X w+Y w*R w+Z w*R w^2)*e₁ w/S w)/S w^3

def radius (w : ℝ) := 426271172187/211001182835+157272826284/1055005914175*w

def reduced (w : ℝ) :=
  11405857255449251520595053812571895807554481375/
    183784918502716443353470392924999883018457723904+
  510350082209241836396300322044193062095476375/
    61261639500905481117823464308333294339485907968*w

variable {w : ℝ}

theorem radius_eq (hw : 0 < w) (sq : w^2 = 105) : R w = radius w := by
  have h : 0 < Y w-2*Z w := by unfold Y Z; linarith only [hw]
  refine (div_eq_iff h.ne').mpr ?_
  unfold X Y Z radius
  linarith only [sq]

set_option maxHeartbeats 800000 in
theorem reduced_eq (hw : 0 < w) (sq : w^2 = 105) : answer w = reduced w := by
  have hr : 0 < R w := by rw [radius_eq hw sq]; unfold radius; positivity
  have h : 0 < S w := by unfold S; positivity
  unfold answer
  refine (div_eq_iff (pow_ne_zero 3 h.ne')).mpr ?_
  have flip {x y z : ℝ} (k : y = x-z) : x-y = z := by linarith only [k]
  apply flip
  rw [div_eq_iff h.ne']
  unfold S
  rw [radius_eq hw sq]
  unfold X Y Z d₁ d₃ e₁ radius reduced
  linarith only [sq,congrArg (· * w) sq,congrArg (· * w^2) sq,congrArg (· * w^3) sq]

theorem positive (hw : 0 < w) (sq : w^2 = 105) :
    147/1000 < answer w ∧ answer w < 148/1000 := by
  have l : 1024/100 < w := by
    by_contra! h
    nlinarith only [sq,hw,h]
  have u : w < 1025/100 := by
    by_contra! h
    nlinarith only [sq,h]
  rw [reduced_eq hw sq]
  unfold reduced
  constructor <;> linarith only [l,u]

end Spectral.ModeSix
