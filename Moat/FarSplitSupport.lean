module

public import Moat.FarSplitOpening
public import Moat.FarSplitMark
public import Moat.FarSplitMain
public import Moat.ArcFillResult

/-! # All four labels and the scale-dependent position of the main correction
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
include m
theorem tag (ht : placed 𝑺 a H ρ U) (hr : ρ < 1/2) : FourLeg.ordered 𝑨 := by
  refine ordered (a:=a) (H:=H) m.box hr ?_
  intro k l p q he
  obtain ⟨hl,hu,hp⟩ := live he
  obtain ⟨h₁,h₂,h₃⟩ := ht p q hu
  obtain ⟨_,_,_,hs,hk,hr',hl'⟩ := separate m h₃ hp
  rw [hl]
  exact ⟨hs,hk,hr',hl',h₁,h₂⟩

theorem shape (ht : placed 𝑺 a H ρ U) :
    ArcFill.shape 𝑸 h D (8*C) ρ (step e) 𝑨 := by
  intro k l p q _ he
  obtain ⟨_,hu,hp⟩ := live he
  obtain ⟨h₁,_,h₃⟩ := ht p q hu
  obtain ⟨hs,hk,hg,_⟩ := separate m h₃ hp
  exact ⟨hs,hk,hg,h₁.2.2⟩

theorem radial :
    Slice.radial 𝒓 (step e) 𝑨 ≤ 4*debt 𝒓 kin 𝑨 := by
  apply Slice.compare
  intro k l p q _ he
  have hs := head_kin m (live he).2.2
  unfold legs
  linarith only [hs,kin_pos l,kin_pos p,kin_pos q]

omit m in
theorem strip (ht : placed 𝑺 a H ρ U)
    (k l p q : Site L) (_ : k+l+p+q = 𝒓) (he : 𝑨 k l p q ≠ 0) :
    height q ≤ H := (ht p q (live he).2.1).2.1.2

end FarSplit
end Moat
