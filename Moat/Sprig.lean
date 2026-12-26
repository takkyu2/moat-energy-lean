module

public import Moat.QuartetTrial

/-! # A symmetric correction attached to an existing particle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sprig
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Quartet
variable {m : X → ℂ} {f : Pair X} {U : Triple X} {H J E S D C : ℝ}

def row (m : X → ℂ) (f : Pair X) (T : Triple X) (i j k l : X) :=
  m i * (f i j + f i k + f i l) * T j k l

def branch (m : X → ℂ) (f : Pair X) (T : Triple X) (i j k l : X) :=
  row m f T j i k l

def orbit (U : Triple X) : Triple X := fun j k l => U j k l + U k j l + U l j k

def four (m : X → ℂ) (f : Pair X) (T : Triple X) : Four X :=
  fun i => -(row m f T i + orbit (branch m f T i))

omit [Fintype X] in
theorem entry (m : X → ℂ) (f : Pair X) (T : Triple X) (i j k l : X) :
    four m f T i j k l = -(row m f T i j k l +
      (row m f T j i k l + row m f T k i j l + row m f T l i j k)) := rfl

omit [Fintype X] in
theorem sym (m : X → ℂ) (f : Pair X) (ht : Sym3 T) : symmetric (four m f T) := by
  have e (i j k l : X) : row m f T i j k l = row m f T i j l k := by
    rw [row,row,ht.1 j k l]
    ring
  have e' (i j k l : X) : row m f T i j k l = row m f T i k j l := by
    rw [row,row,ht.2 j k];ring
  constructor
  · intro i
    constructor
    · intro j k l
      rw [entry,entry,e i j k l,e j i k l]
      ring
    intro j k
    funext l
    rw [entry,entry,e' i j k l,e l i j k]
    ring
  intro i j
  funext k l
  rw [entry,entry,e' k i j l,e' l i j k]
  ring

omit [Fintype X] in
theorem cancel (m : X → ℂ) (hf : ∀ i, f i i = 1) (T : Triple X) (i j k : X) :
    (four m f T i i + (2*m i) • T i) j k =
      -((2*m i)*(f i j+f i k)*T i j k +
        (m j*(2*f j i+f j k)*T i i k + m k*(2*f k i+f k j)*T i i j)) := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,entry,row,hf]
  ring

end Sprig
end Moat
