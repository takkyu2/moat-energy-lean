module

public import Moat.FennelGate
public import Moat.ChiveBlocks

/-! # An operator estimate from two finite cardinality bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

omit [NeZero L] in
theorem sparse {U J : Type} [Fintype U] [Fintype J]
    {A : U → J → ℂ} {s : U → Finset J} {p : J → Finset U}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hs : ∀ u, ((s u).card:ℝ) ≤ b) (hp : ∀ j, ((p j).card:ℝ) ≤ d)
    (hf : ∀ u j, A u j ≠ 0 → j ∈ s u ∧ u ∈ p j ∧ ‖A u j‖^2 ≤ a) :
    Chive.Bound A (b*d*a) := by
  refine ⟨by positivity,?_⟩
  intro E _ _ v
  have hr (u : U) : ‖∑ j, A u j • v j‖^2 ≤ b*∑ j, ‖A u j • v j‖^2 := by
    refine (Chive.sparse (s u) (fun j => A u j • v j) ?_).trans
      (mul_le_mul_of_nonneg_right (hs u) (sum_nonneg fun _ _ => sq_nonneg _))
    intro j hj
    rw [show A u j = 0 from Classical.byContradiction fun h => hj (hf u j h).1,zero_smul]
  refine (sum_le_sum (s:=univ) fun u _ => hr u).trans ?_
  rw [←mul_sum,sum_comm,mul_assoc b d a,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_subset (subset_univ (p j)) fun u _ hu => by
    rw [show A u j = 0 from Classical.byContradiction fun h => hu (hf u j h).2.1,zero_smul,norm_zero]
    norm_num]
  refine (sum_le_sum (g:=fun _ => a*‖v j‖^2) fun u _ => ?_).trans ?_
  · by_cases hh : A u j = 0
    · rw [hh,zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (hf u j hh).2.2 (sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_assoc d]
  exact mul_le_mul_of_nonneg_right (hp j) (by positivity)

def ball (r : ℝ) (k : 𝑲) := univ.filter fun j => gap j k ≤ r

theorem count (hr : 0 < r) (hh : 2*r ≤ 1/2) (hl : 1 ≤ 2*r*L) (k : 𝑲) :
    ((ball r k).card:ℝ) ≤ 36*(2*r)^2*𝑽 := by
  refine le_trans ?_ (Aperture.disk_card (by positivity) hh hl)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun j => j-k) ?_ ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(Aperture.gap_sub j k).trans
      (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 (by norm_num))⟩
  exact fun _ _ _ _ h => sub_left_inj.mp h

end Fennel
end Moat
