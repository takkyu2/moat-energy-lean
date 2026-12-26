module

public import Moat.FarSplitMain

/-! # Summing the sharp two-particle rate over the fixed legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
local notation "𝑸" => pole L e
local notation "𝑷" => prob e C H h D
local notation "𝒓" => 𝑺+pole L e
local notation "𝑨" => main e C H h D U
local notation "𝑫" => Scatter.prob C H h D
variable (m : Scatter.Range L r K (a/2) C ε H h D)
def amount (Q : Site L) (A : Array4 L ℝ) :=
  𝑽^3*scan (𝑺+Q) (fun k l p q => energy Q (𝑺-p-q) k * A k l p q^2)

def budget (U : Duet.Kernel L) :=
  𝑽^2 * ∑ q, ∑ p, Contour.cost (momentum (𝑺-p-q))*U p q^2

theorem amount_eq :
    amount 𝑸 𝑨 = 𝑽^2 * ∑ q, ∑ p, (𝑽*∑ k,
      energy 𝑸 (𝑺-p-q) k * 𝑷 (𝑺-p-q) k^2)*U p q^2 := by
  rw [amount,←scan_ab]
  simp only [scan,ab,evaluate,mul_pow,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include m in
theorem amount_le (ht : placed 𝑺 a H ρ U)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y) :
    amount 𝑸 𝑨 ≤ budget U / (r^4*Y) := by
  rw [amount_eq,budget,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [sum_div]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => ?_
  by_cases hu : U p q = 0
  · simp [hu]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (bound m hc hs hy (ht p q hu).2.2 e).2 (sq_nonneg _)

theorem positive (U : Duet.Kernel L) : 0 ≤ budget U := by
  unfold budget Contour.cost Contour.J;positivity

theorem scaled (w : ℝ) (U : Duet.Kernel L) :
    w^2 * budget U = 𝑽^2*(∑ q, ∑ p, Tiles.mass w (𝑺-p-q)*U p q^2) := by
  simp only [budget,Tiles.mass,mul_assoc,←mul_sum]
  ring

end FarSplit
end Moat
