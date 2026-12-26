module

public import Moat.CradleBound

/-! # A common test with one, two and three creation operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ} {f : I → Wave X} {V : I → I → Wave X}
    {T : I → I → I → Wave X}

def raised (H : I → X → ℂ) (T : I → I → I → Wave X) (i j : I) :=
  Cradle.form H (T i j)

def joined (H : I → X → ℂ) (V : I → I → Wave X) (T : I → I → I → Wave X) (i j : I) :=
  V i j + raised H T i j

def pack (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X)
    (T : I → I → I → Wave X) (i : I) :=
  f i + Cradle.test H (V i) (T i)

def build (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X)
    (T : I → I → I → Wave X) :=
  Cradle.form H (pack H f V T)

def slice (H : I → X → ℂ) (T : I → I → I → Wave X) (i j u v : I) :=
  lower (H j) (T i u v)

def rest (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X)
    (T : I → I → I → Wave X) (i j : I) :=
  drift H f i j + Cradle.test H (row H V i j) (slice H T i j)

def double (T : I → I → I → Wave X) (i j k : I) := (2:ℂ) • T i j k

def Sym (T : I → I → I → Wave X) : Prop := ∀ i j k, T i j k = T i k j

theorem inside (hH : Canon H r) (hT : Sym T) (i j : I) :
    lower (H j) (Cradle.test H (V i) (T i)) =
      Cradle.test H (row H V i j) (slice H T i j) + (r:ℂ) • joined H V (double T) i j := by
  have hh (u : I) : lower (H j) (pile H (V i) (T i) u) =
      pile H (row H V i j) (slice H T i j) u + (r:ℂ) • T i j u := by
    unfold pile row slice
    rw [map_add,pull hH,hT i u j,←add_assoc]
  rw [Cradle.test,pull hH]
  simp only [hh]
  simp only [Cradle.test,Cradle.form,map_add,map_smul,sum_add_distrib,←smul_sum,
    joined,raised,pile,double,smul_add]
  module

theorem commute (hH : Canon H r) (hT : Sym T) (f : I → Wave X) (V : I → I → Wave X) :
    drift H (pack H f V T) =
      fun i j => rest H f V T i j + (r:ℂ) • joined H V (double T) i j := by
  funext i j
  rw [drift,pack,map_add,inside hH hT,←add_assoc]
  rfl

end Sumac
end Moat
