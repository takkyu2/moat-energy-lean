module

public import Moat.TruncatedChoice

/-! # The deleted annihilation field in a fixed compression sector
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
def cutset (j : Occ 𝑲) := univ.filter fun x => j x ≠ 0

def removed (j : Occ 𝑲) (ψ : 𝑿) (x : 𝑲) := part j (bad ψ x)

def Localized (S : Finset 𝑲) (D : 𝑲 → 𝑿) : Prop :=
  ∀ x ∉ S, Fits .hard (D x) ∧ HC.empty x (D x) = 0

theorem count_sites (j : Occ 𝑲) : (cutset j).card ≤ number j := by
  rw [cutset,card_filter,number]
  refine sum_le_sum fun x _ => ?_
  split <;> omega

theorem positions (j : Occ 𝑲) (ψ : 𝑿) (c : ℂ) :
    Localized (cutset j) (fun x => c • removed j ψ x) := by
  intro x hx
  have hx' : j x = 0 := by simpa [cutset] using hx
  refine ⟨(part_hard _ _).smul _,?_⟩
  rw [map_smul,show HC.empty x (removed j ψ x) = 0 from ?_,smul_zero]
  ext m
  by_cases hm : m x = 0 <;>
    simp [HC.empty_apply,removed,part_apply,bad,Crush.occupied,HC.keep_apply,hm,hx']

theorem split_mode (ψ : 𝑿) (j : Occ 𝑲) (k : 𝑲) :
    mode k (part j ψ) + fourier (removed j ψ) k = part j (mode k ψ) := by
  simp only [mode_apply,fourier,part_erase,removed,bad,occupied_apply,HC.erase_apply,
    map_sum,map_smul,map_sub,smul_sub,sum_sub_distrib,add_sub_cancel]

theorem split_bad (ψ : 𝑿) :
    ∑ j ∈ tags ψ, ∑ x, ‖removed j ψ x‖^2 ≤ pairs ψ := by
  rw [sum_comm]
  exact (sum_le_sum fun x _ => split_le (bad ψ x) (tags ψ)).trans (bad_le ψ)

end Nettle
end Moat
