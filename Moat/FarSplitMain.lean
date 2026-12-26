module

public import Moat.FarSplitRate
public import Moat.FourLegFace

/-! # The unsymmetrized main Fourier assignment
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
def main (e : Bool) (C H h D : ℝ) (U : Duet.Kernel L) (k l p q : Site L) :=
  if k+l+p+q = 𝑺 + pole L e then U p q * prob e C H h D (𝑺-p-q) k else 0

theorem live (ha : main e C H h D U k l p q ≠ 0) :
    l = pole L e + (𝑺-p-q)-k ∧ U p q ≠ 0 ∧ prob e C H h D (𝑺-p-q) k ≠ 0 := by
  rw [main] at ha
  split at ha
  · rename_i hx
    refine ⟨?_,left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
    calc
      l = (k+l+p+q)-k-p-q := by abel
      _ = _ := by rw [hx];abel
  exact False.elim (ha rfl)

theorem evaluate (k p q : Site L) :
    main e C H h D U k (rest (𝑺 + pole L e) k p q) p q = U p q * prob e C H h D (𝑺-p-q) k :=
  ite_eq_left (by unfold rest;abel)

theorem face_main (hu : ∀ p q, U p q ≠ 0 → ∑ k, prob e C H h D (𝑺-p-q) k = 1) :
    face (𝑺+pole L e) (main e C H h D U) = U := by
  funext p q
  rw [face_alt]
  simp only [evaluate,←mul_sum]
  by_cases hz : U p q = 0
  · rw [hz,zero_mul]
  rw [hu p q hz,mul_one]

end FarSplit
end Moat
