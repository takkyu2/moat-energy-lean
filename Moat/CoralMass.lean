module

public import Moat.CoralMove
public import Moat.OliveScreen

/-! # Mass of the two components on the total momentum grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

theorem together (T : Skein.Input L Bool E) (P : Site L) :
    fourier (fun y => ∑ i, T y i) P = ∑ i, slice T P i := by
  simp only [slice,fourier,smul_sum]
  exact sum_comm

theorem mass (ha : ∀ y, Ray.aligned (T y)) :
    (∑ P, ∑ i, ‖slice T P i‖^2) ≤ ∑ y, ‖∑ i, T y i‖^2 := by
  rw [sum_comm]
  simp only [slice,parseval]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simp only [Fintype.sum_bool,norm_add_sq (𝕜:=ℂ)]
  linarith! only [ha y true false]

theorem summed (w : ℝ) (H : Bool → Site L → ℝ) (T : Skein.Input L Bool E) :
    (∑ P, ∑ k, toll w H T k (P-k)) = Hazel.gap w H T := by
  rw [sum_comm]
  exact sum_congr rfl fun k _ => Equiv.sum_comp (Equiv.subRight k) (toll w H T k)

end Coral
end Moat
