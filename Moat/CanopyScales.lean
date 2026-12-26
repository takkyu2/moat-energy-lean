module

public import Moat.RulerGrowth
public import Moat.BoughFrame
public import Moat.Asymptotic

/-! # Fitting powers to each positive dilute density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
def X (n : ℝ) := exp (log n/1600)
def Y (n : ℝ) := √(twiceLog n)
def A (n : ℝ) := 1/(Y n)^10
def F (n : ℝ) := 1/(Y n)^4
def W (n : ℝ) := (X n)^800 / Y n
def S (n : ℝ) := (1+X n)*(X n)^800
def B (x : ℝ) := ⌈1/x^Ruler.size⌉₊
def J (x : ℝ) (k : ℕ) := ⌈1/x^k⌉₊+1
def P (n : ℝ) := 4 * J (X n) 860
def R (n : ℝ) := J (X n) 820
instance (n : ℝ) : NeZero (P n) := ⟨by unfold P J; positivity⟩

theorem positive (n : ℝ) : 0 < X n := exp_pos _
theorem root (hn : 0 < n) : X n ^ 1600 = n := by
  have h := positive n
  rw [←exp_log (by positivity : 0 < X n^1600),log_pow,X,log_exp]
  push_cast
  rw [show (1600:ℝ)*(log n/1600) = log n by ring,exp_log hn]

theorem infinity : Tendsto Y 𝓵 atTop := tendsto_sqrt_atTop.comp twice_top
theorem vanish : Tendsto (fun n => 1/Y n) 𝓵 (𝓝 0) := by
  simpa only [one_div] using! infinity.inv_tendsto_atTop
theorem base : ∀ᶠ n in 𝓵, Base (B (X n)) (X n) (Y n) := by
  filter_upwards [Dilute.small,infinity.eventually (eventually_ge_atTop (10^200:ℝ))]
    with n hn hy
  have hx := positive n
  have he : Y n^2 = twiceLog (X n^1600) := by
    rw [root hn.1]; exact sq_sqrt (twice_pos hn.2.2).le
  refine ⟨hx,hy,(separated hx hy (by rw [root hn.1]; exact hn.2.2) he).1,?_⟩
  exact (div_le_iff₀ (pow_pos hx _)).mp (Nat.le_ceil _)

theorem zero : Tendsto X 𝓵 (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun n => (positive n).le)
    (base.mono fun _ s => s.axis.le (Bough.tax s)) vanish

theorem angle : Tendsto A 𝓵 (𝓝 0) := by
  simpa only [zero_pow (by decide : 10 ≠ 0),div_pow,one_pow] using! vanish.pow 10
theorem filter_width : Tendsto F 𝓵 (𝓝 0) := by
  simpa only [zero_pow (by decide : 4 ≠ 0),div_pow,one_pow] using! vanish.pow 4
theorem fine : Tendsto (fun n => X n/A n^8) 𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ vanish
  · exact base.mono fun _ s =>
      div_nonneg s.xpos.le (pow_nonneg (Bough.threshold s).pos.le _)
  exact base.mono fun _ s => (s.axis.div ((Bough.threshold s).pow 8)).le (Bough.tax s)

end Canopy
end Moat
