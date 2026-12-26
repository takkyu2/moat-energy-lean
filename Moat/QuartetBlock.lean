module

public import Moat.QuartetFourier

/-! # Normalized block estimates valid through grade four
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quartet
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}

variable {w : Wave (Site B)} {m : Site B → ℂ} {G H D : ℝ}
open Moat.Duet

theorem size (hv : w 0 = 0) (ha : ∀ i, ‖ann i w‖^2 ≤ a^2) (ha' : 0 ≤ a) :
    ‖w‖ ≤ B*a := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_mass _).trans ?_
  rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Moat.mass]
  refine (sum_le_sum fun i _ => ha i).trans_eq ?_
  simp [sq];ring

theorem block_rates (hw : Cap 4 w) (hv : w 0 = 0) (hm : ∀ i, ‖m i‖ = t)
    (ha : ∀ i, ‖ann i w‖^2 ≤ a^2) (ha' : 0 ≤ a)
    (hd : ∀ i, ‖source w (m i) i‖^2 ≤ D^2) (hd' : 0 ≤ D)
    (hg : ∀ i, ‖ga i w‖^2 ≤ G^2) (hg' : 0 ≤ G)
    (hh : ∀ i, ‖ga2 i w‖^2 ≤ H^2) (hh' : 0 ≤ H) :
    (∀ i, ‖ann i (Graft.block w)‖ ≤ overhead B a * a) ∧
    (∀ i, ‖coincide (m i) i (Graft.block w)‖ ≤ leakage B t a D) ∧
    (∀ i, ‖ga i (Graft.block w)‖ ≤ overhead B a * G) ∧
    (∀ i, ‖ga2 i (Graft.block w)‖ ≤ overhead B a * H) := by
  have hu := size hv ha ha'
  have he : growth w ≤ overhead B a :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hp := overhead_nonneg B ha'
  refine ⟨fun i => (block_ann hw hv i).trans (mul_le_mul he
    (le_of_sq_le_sq (ha i) ha') (norm_nonneg _) hp),?_,fun i =>
    (block_ga hw hv i).trans (mul_le_mul he (le_of_sq_le_sq (hg i) hg') (norm_nonneg _) hp),
    fun i => (block_ga2 hw hv i).trans (mul_le_mul he (le_of_sq_le_sq (hh i) hh') (norm_nonneg _) hp)⟩
  intro i
  refine (block_contact hw hv _ i).trans ?_
  rw [defect,hm,leakage]
  exact add_le_add (add_le_add (mul_le_mul he (le_of_sq_le_sq (hd i) hd')
    (norm_nonneg _) hp) (mul_le_mul_of_nonneg_left (ha i) (by norm_num)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (by positivity))

end Quartet
end Moat
