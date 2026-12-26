module

public import Moat.AzaleaCombine
public import Moat.CloveAccount

/-! # Splitting the occupation losses between the two return inputs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Elm
open Moat.Skein Moat.Mirror Moat.Quill
variable {L : ℕ} [NeZero L] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {a r h d b D A t β R Y η g₀ M W : ℝ} {S : Finset (Site L)}
    {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → J → Op I (Site L)}
    {T : Input L K (Wave (Space I (Site L)))}
local notation "𝑉" => volume L
local notation "𝕊" => Stem.input r U ψ
local notation "𝕋" => Flux.incoming r V ψ
local notation "𝔾" => Aegis.main I r S

def leftover (a r h d D : ℝ) (S : Finset (Site L)) (T : Input L K (Wave (Space I (Site L)))) :=
  lossFactor a * (2*r*h*(4^4*D*raw T)+(6*r^2/h)*
    (4^6*D*single d (Aegis.main I r S) T+4^8*D*Skein.pair d (Aegis.main I r S) T))

theorem split :
    lossFactor a * remainder r h d b D 𝔾 𝕊 (Azalea.append 𝕋 T) =
      Flux.defect a r h d b D S U V ψ + leftover a r h d D S T := by
  unfold Flux.defect leftover remainder
  rw [Azalea.raw_append,Azalea.single_append,Azalea.pair_append]
  ring

end Elm
end Moat
