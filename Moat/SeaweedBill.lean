module

public import Moat.SeaweedDual
public import Moat.SeaweedSubtract
public import Moat.SeaweedShift

/-! # Monotone contact budget including dispersion on the direct leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
local notation "𝑯₀" => main I r (∅ : Finset 𝑲)
local notation "𝑹" => record I r
open Moat.Nettle Moat.Chords
variable {Z U : Site L → Wave (Space I (Site L))} {S : Finset (Site L)} {G H R T : ℝ}
set_option maxHeartbeats 700000
def mark (r b A G t J Q E : ℝ) :=
  amount r b A (2*(t^2*E+J+34*4^12*Q)+2*G) E

theorem grow {t J Q Q' E' : ℝ} (hb : 0 < b) (hQ : Q ≤ Q') (hE : E ≤ E') :
    mark r b A G t J Q E ≤ mark r b A G t J Q' E' := by
  unfold mark
  exact Seaweed.mono hb le_rfl (by gcongr) hE

def price (r b A G t J Q E M V C : ℝ) := √(mark r b A G t J Q E)*√V + √M*√C

theorem raise_price {t J Q Q' E' M V C : ℝ} (hb : 0 < b) (hQ : Q ≤ Q') (hE : E ≤ E') :
    price r b A G t J Q E M V C ≤ price r b A G t J Q' E' M V C :=
  add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (grow hb hQ hE)) (sqrt_nonneg _)) le_rfl

end Seaweed
end Moat
