module

public import Moat.MossCut

/-! # Two pinned sites controlled by one absolute marginal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

open Moat.Duet
variable {Q : Site B} {f : Site B → ℝ} {U : Kernel B} {D G H J : ℝ}
local notation "𝑻" => (three Q U)
local notation "𝒛" => (tone Q t)
local notation "𝑨" => (Sprig.four 𝒛 (cut B N) 𝑻)

def absolute (U : Kernel B) (q : Site B) := ∑ p, |U p q|

theorem pinned (h : Axis Q) (U : Kernel B) (x y : Site B) :
    weight (three Q U x y) ≤ 4 * first (absolute U) := by
  have hu (q : Site B) : ‖Duet.spread (fun p => joint Q U x p q) y‖ ≤
      absolute U q + absolute U (-q) := by
    have he : absolute U (-q) = ∑ p, |U (-p) (-q)| := by
      symm
      exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
    rw [he,absolute,←sum_add_distrib,Duet.spread]
    refine (norm_sum_le ..).trans (sum_le_sum fun p _ => ?_)
    rw [norm_mul,phase_norm,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [joint_sq h]
    nlinarith only [sq_abs (U p q),sq_abs (U (-p) (-q)),sq_nonneg (U p q),
      sq_nonneg (U (-p) (-q)),mul_nonneg (abs_nonneg (U p q)) (abs_nonneg (U (-p) (-q)))]
  have hs (q : Site B) : ‖Duet.spread (fun p => joint Q U x p q) y‖^2 ≤
      2*(absolute U q^2+absolute U (-q)^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hu q) 2).trans
      (by nlinarith only [sq_nonneg (absolute U q-absolute U (-q))])
  change weight (Duet.spread (fun q => Duet.spread (fun p => joint Q U x p q) y)) ≤ _
  rw [Duet.mass,first]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => hs q) (volume_pos B).le).trans_eq ?_
  have he : ∑ q, absolute U (-q)^2 = ∑ q, absolute U q^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  rw [←mul_sum,sum_add_distrib,he]
  ring

end Moss
end Moat
