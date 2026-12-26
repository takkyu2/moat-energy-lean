module

public import Moat.FarSplitSide

/-! # Unit outgoing mass and sharp scattering rate for either pole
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
def energy (Q v k : Site L) := kin v + kin k + kin (Q+v-k)

theorem inv_kin (e : Bool) (k : Site L) : kin (turn e k) = kin k := by
  cases e <;> simp [turn,kin_neg]

theorem toll (e : Bool) (v k : Site L) :
    Weave.toll 𝑺 Weave.dispersion (incoming e v) (turn e k) = energy (pole L e) v k := by
  rw [Weave.toll,partner,energy]
  change kin (-turn e v) + kin (turn e k) + kin (turn e _) = _
  rw [kin_neg,inv_kin,inv_kin,inv_kin]

theorem moment (e : Bool) (C H h D : ℝ) (v : Site L) :
    𝑽 * (∑ k, energy (pole L e) v k * prob e C H h D v k ^ 2) =
      Weave.rate 𝑺 (incoming e v) (Scatter.prob C H h D) := by
  rw [Weave.rate,Weave.moment,←sum_turn e (fun k => Weave.toll 𝑺 Weave.dispersion
    (incoming e v) k * Scatter.prob C H h D (incoming e v) k^2)]
  simp only [toll,prob]

theorem bound (m : Scatter.Range L r K (a/2) C ε H h D)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y)
    (hv : regular a H v) (e : Bool) :
    (∑ k, prob e C H h D v k) = 1 ∧
    𝑽*(∑ k, energy (pole L e) v k * prob e C H h D v k ^ 2) ≤
      Contour.cost (momentum v)/(r^4*Y) := by
  have hu := low m.even e hv
  have he := (volume_pos L).trans_le (m.room hc hu hs hy)
  constructor
  · unfold prob
    rw [sum_turn]
    exact Scatter.prob_sum he
  rw [moment]
  have hx := m.rate_le hc hu hs hy
  rw [incoming_jac m.even] at hx
  exact hx

end FarSplit
end Moat
