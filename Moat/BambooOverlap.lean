module

public import Moat.BambooBranch
public import Moat.YarrowResult

/-! # The observed mode contracts exactly with every retained Fourier mode
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

open Moat.Mirror Moat.Aegis
local notation "𝑯" => main I r S
local notation "𝑭" => main I r (∅ : Finset 𝑲)
local notation "𝑿" => Space I 𝑲
local notation "𝒀" => Wave 𝑿

theorem identity (hr : 1 < r) (hk : k ∉ S) (x : 𝑲) :
    ∑ y, overlap (𝑭 x) (𝑯 y) * plane k y = (r:ℂ)*plane k x := by
  have hh (z : 𝑿) : ∑ y, conj (𝑯 y z) * plane k y =
      ∑ y, conj (𝑭 y z) * plane k y := by
    simpa only [map_sum,map_mul,starRingEnd_self_apply,mul_comm (plane k _)] using
      congrArg (conj : ℂ → ℂ) (outside r hk z).symm
  have he (A : 𝑲 → 𝑿 → ℂ) :
      ∑ y, overlap (𝑭 x) (A y)*plane k y =
      ∑ z, 𝑭 x z*∑ y, conj (A y z)*plane k y := by
    simp only [overlap,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  rw [he]
  simp_rw [hh]
  rw [←he, sum_eq_single x]
  · rw [main_gram I hr ∅ x x,ite_eq_left rfl]
  · intro y _ hy
    rw [main_gram I hr ∅ x y,ite_eq_right (Ne.symm hy),zero_mul]
  · simp

theorem one (hr : 1 < r) (x : 𝑲) {u : 𝑲 → 𝒀} (hs : ∀ p, u p ≠ 0 → p ∉ S) :
    ∑ y, overlap (𝑭 x) (𝑯 y) • (∑ p, plane p y • u p) =
      (r:ℂ) • ∑ p, plane p x • u p := by
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : u p = 0
  · simp [h]
  rw [←sum_smul,identity hr (hs p h)]

end Bamboo
end Moat
