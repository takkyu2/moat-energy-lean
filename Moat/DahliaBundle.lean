module

public import Moat.DahliaGather

/-! # The weighted displacement column has the correct local moments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

open Moat.LocalTest Moat.Guard
variable {X : Type} [Fintype X] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def bundle (w : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) (x : 𝑲) (i : 𝑲 × 𝑲) :=
  (√(density w i.1):ℂ) • U i.1 x i.2

theorem freq (w : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) (z m k : 𝑲) :
    fourier (fun x => bundle w U x (z,m)) k =
    (√(density w z):ℂ) • fourier (fun x => U z x m) k := by
  simp only [bundle,fourier,smul_sum,smul_comm (conj _)]

theorem sum_pair (f : 𝑲 × 𝑲 → ℝ) : (∑ i, f i) = ∑ z, ∑ m, f (z,m) := Fintype.sum_prod_type f

omit [Fintype X] in
theorem raw (hw : 0 < w) (U : 𝑲 → 𝑲 → 𝑲 → Wave X) :
    Skein.raw (bundle w U) = ∑ z, density w z * Skein.raw (U z) := by
  simp only [Skein.raw,sum_pair,bundle,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (density_pos hw _).le,mul_sum]
  exact sum_comm

theorem moments (hw : 0 < w) (d : ℝ) (H : 𝑲 → X → ℂ) (U : 𝑲 → 𝑲 → 𝑲 → Wave X) :
    Skein.single d H (bundle w U) + Skein.pair d H (bundle w U) =
      ∑ z, density w z*(Skein.single d H (U z)+Skein.pair d H (U z)) := by
  simp only [Skein.single,Skein.pair,localMass,twice,sum_pair,bundle,
    map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (density_pos hw _).le,mul_add,mul_sum,sum_add_distrib]
  congr 1 <;> exact sum_comm

theorem away (U : 𝑲 → 𝑲 → Wave X) (H : 𝑲 → X → ℂ) (d : ℝ) (h : U = 0) :
    Skein.raw U = 0 ∧ Skein.single d H U + Skein.pair d H U = 0 := by
  simp [h,Skein.raw,Skein.single,Skein.pair,localMass,twice]

omit [Fintype X] in
theorem parseval_sum (U : 𝑲 → 𝑲 → Wave X) :
    (∑ k, ∑ m, ‖fourier (fun u => U u m) k‖^2) = Skein.raw U := by
  rw [Skein.raw,sum_comm]
  simp_rw [parseval]
  exact sum_comm

end Dahlia
end Moat
