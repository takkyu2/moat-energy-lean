module

public import Moat.FourBillSide

/-! # A physical quartet with its sharp contact and kinetic bounds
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
theorem two {p q : ℝ} (hp : p ≤ x) (hq : q ≤ x) (t : ℝ) :
    t^2/2*(p+q) ≤ t^2*x :=
  (mul_le_mul_of_nonneg_left (add_le_add hp hq) (by positivity : 0 ≤ t^2/2)).trans_eq
    (by ring)

theorem result (m : Scatter.Range L r K (a/2) C ε H h D)
    (j : ArcFill.Grid L β Z h D H (8*C) ρ)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y)
    (hr : ρ < 1/2) (hL : 4 ∣ L) (hi : 0 < H) (hl : 1 ≤ H*L)
    (hu : 0 < u) (hv : u ≤ 1) (hp : ρ ≤ u^2) (hh : H ≤ ρ) (he : 0 < η)
    (ha : 0 < a) (hg : H ≤ (a/2)^2) (hw : 2*(10^46*(H/(a/2))) ≤ ρ)
    (hz : ρ < a/2) (ht : Pollen.active 𝑺 a T) (hf : Duet.Full 𝑺 T) (t : ℝ) :
    let T₀ := cut 𝑺 H T
    let U := first a T₀
    let b := FarSplit.limit r ε Y U
    let n := Duet.second U
    ∃ A : Array4 L ℂ, Quartet.symmetric A ∧ ∀ p : Site L,
      cube (A p)/6 ≤ t^2*occupation η Z H h u b n ∧
      cube (stencil A p)/6 ≤ t^2*motion η Z C H h u b n ∧
      cube (stencil (stencil A) p)/6 ≤ t^2*bending η Z C H h D u b n ∧
      square (A p p + (2*Duet.tone 𝑺 t p) • Duet.three 𝑺 T p) ≤
        8*t^2*defect Z C H ρ h u b n (Duet.second (T-T₀)) := by
  obtain ⟨h₀,h₁⟩ := project hL ha hi hg hw hz ht
  have h₂ := SplitLeg.full (H:=H) hf
  have pair := side m j hc hs hy hr hL hi hl hu hv hp hh he h₁
    (TipSplit.swap_last h₂) (TipSplit.placements h₂ h₀) T
  let U := first a (cut 𝑺 H T)
  let F := fun e => extra e C H h D β Z u U
  have h₃ := pair false
  have h₄ := pair true
  dsimp only at h₃ h₄
  rw [show 𝑺 + FarSplit.pole L true = 0 from add_neg_cancel 𝑺] at h₄
  obtain ⟨hf₀,hf₁,hf₂,hf₃,hf₄⟩ := h₃
  obtain ⟨hg₀,hg₁,hg₂,hg₃,hg₄⟩ := h₄
  obtain ⟨hv₀,hv₁⟩ := FourLeg.result (Duet.axis hL) he hf₀ hg₀ t (F false) (F true) T
  refine ⟨_,hv₀,fun p => ?_⟩
  obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := hv₁ p
  refine ⟨hc₁.trans (two hf₁ hg₁ t),hc₂.trans (two hf₂ hg₂ t),
    hc₃.trans (two hf₃ hg₃ t),hc₄.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hf₄ hg₄)
    (by positivity : 0 ≤ 4*t^2)).trans_eq (by ring)

end FourBill
end Moat
