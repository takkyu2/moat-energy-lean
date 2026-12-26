module

public import Moat.FourBillJoin

/-! # Four estimates at fixed carrier sign
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourBill
open FourLeg Graft SplitLeg
variable {L : ℕ} [NeZero L] {Q k l p q : Site L} {e : Bool}
    {t a b Y w h H D K C ε η r ρ β Z u x y z : ℝ} {T U : Duet.Kernel L}
    {V R J : Array4 L ℝ} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
def extra (e : Bool) (C H h D β Z u : ℝ) (U : Duet.Kernel L) :=
  TipSplit.main e u U - FarSplit.repair e C H h D β Z U

theorem side (m : Scatter.Range L r K (a/2) C ε H h D)
    (j : ArcFill.Grid L β Z h D H (8*C) ρ)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y)
    (hr : ρ < 1/2) (hL : 4 ∣ L) (hi : 0 < H) (hl : 1 ≤ H*L)
    (hu : 0 < u) (hv : u ≤ 1) (hp : ρ ≤ u^2) (hh : H ≤ ρ) (he : 0 < η)
    (ht : placed 𝑺 a H ρ U)
    (ho : Slice.swap (TipSplit.last U) = TipSplit.last U) {T₀ : Duet.Kernel L}
    (hw : U + Slice.swap U + TipSplit.last U = T₀) (T : Duet.Kernel L) (e : Bool) :
    let V := FarSplit.main e C H h D U
    let F := extra e C H h D β Z u U
    let P := 𝑺 + FarSplit.pole L e
    let b := FarSplit.limit r ε Y U
    let n := Duet.second U
    ordered V ∧
    FourLeg.quote P η (flat L) V F ≤ occupation η Z H h u b n ∧
    FourLeg.quote P η kin V F ≤ motion η Z C H h u b n ∧
    FourLeg.quote P η bend V F ≤ bending η Z C H h D u b n ∧
    Duet.second (row P (V+F) - T) ≤ defect Z C H ρ h u b n (Duet.second (T-T₀)) := by
  obtain ⟨ha,hb,hd,hv',hf,hg,hi',hq⟩ := FarSplit.result m j hc hs hy hr ht e
  obtain ⟨hv₁,hk,hb₁,hd₁⟩ := TipSplit.result hL hi hl hu hv hp hh ht ho e
  exact ⟨ha,flat_bound he hv' hv₁ hf,mix_bound he kin_pos hb hk hg,
    mix_bound he bend_pos hd hb₁ hi',rowerr hw hq hd₁ T⟩

end FourBill
end Moat
