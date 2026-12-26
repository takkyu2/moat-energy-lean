module

public import Moat.FarSplitBend
public import Moat.FarSplitPay

/-! # A disjoint sharp correction for the two regular trimer legs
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
def limit (r ε Y : ℝ) (U : Duet.Kernel L) :=
  (1+8*ε^2)*(FarSplit.budget U/(r^4*Y))

theorem result (m : Scatter.Range L r K (a/2) C ε H h D)
    (j : ArcFill.Grid L β Z h D H (8*C) ρ)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y)
    (hr : ρ < 1/2) (ht : placed 𝑺 a H ρ U) (e : Bool) :
    let b := limit r ε Y U
    let V := main e C H h D U
    let P := 𝑺 + pole L e
    let R := repair e C H h D β Z U
    FourLeg.ordered V ∧
    debt P kin V ≤ b ∧ debt P bend V ≤ (17*C*D)^2*b ∧
    Slice.total P V ≤ 4*b/h^2 ∧
    Slice.total P R ≤ ArcFill.fraction Z H h * (4*b)/h^2 ∧
    debt P kin R ≤ fee Z C H h*b ∧ debt P bend R ≤ 9*(fee Z C H h*b) ∧
    Duet.second (row P (V-R) - (U + Slice.swap U)) ≤
      ArcFill.loss Z (8*C) H ρ h * (4*b) := by
  obtain ⟨hu,hb⟩ := price m ht hc hs hy (e:=e)
  have he := pay m j ht hb
  rw [hu] at he
  exact ⟨tag m ht hr,hb,(bend_bound m ht).trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)),he⟩

end FarSplit
end Moat
