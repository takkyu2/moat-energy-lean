module

public import Moat.MossRates

/-! # Logarithmic quartic correction with only a pair and a trimer left to choose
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

theorem trial (hr : 0 < R) (hB : 2*R ≤ B) (hN : 0 < N)
    (hq : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q U)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha : level f U + mass4 U t N/6 ≤ a^2) (ha' : 0 ≤ a)
    (hd : first (Duet.residual t f U) + loss4 U t N ≤ D^2) (hd' : 0 ≤ D)
    (hg : expense Q f U + motion4 Q U t N/6 ≤ G^2) (hg' : 0 ≤ G)
    (hh : expense Q (push f) (lift Q U) + 24*motion4 Q U t N/6 ≤ H^2) (hh' : 0 ≤ H)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B a * a) ≤ t) :
    (∀ v : ℝ, 0 < v → n + loss R B t a D ≤ (t-4*(overhead B a * a))^2 →
      reduced .hard n ≤ Duet.cost R B a G + Mosaic.Ramp.bend R (overhead B a*a) (overhead B a*H)/v +
        (9+v)*loss R B t a D) ∧
    (∀ U : ℝ, ∀ hU : 0 < U, n ≤ (t-4*(overhead B a * a))^2 →
      reduced (.finite U hU) n ≤ Duet.cost R B a G + U/2*loss R B t a D) := by
  have hp := Sprig.sym 𝒛 (cut B N) (three_sym hu)
  have he := rates hq hu ht hN
  refine Quartet.trial hr hB hq hf hu hp hm ht ?_ ha' ?_ hd' ?_ hg' ?_ hh' hn hn' hs
  · intro x
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (he x).1 (by norm_num))) ha
  · intro x
    rw [add_assoc]
    exact (add_le_add le_rfl (he x).2.1).trans hd
  · intro x
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (he x).2.2.1 (by norm_num))) hg
  intro x
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (he x).2.2.2 (by norm_num))) hh

end Moss
end Moat
