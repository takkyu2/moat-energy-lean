module

public import Moat.PlateauKernel

/-! # The disk filter in the common bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sieve
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


variable {σ : Site L → ℝ}

theorem gate {ε : ℝ} (h : Plateau.Window s r ε Z) :
    Bounded (Plateau.gate Z (Aperture.disk L r) (Aperture.disk L (r+16*s))) :=
  ⟨(Plateau.values h).1,fun x => (Plateau.sum_norm h x).trans (by norm_num)⟩

end Sieve
end Moat
