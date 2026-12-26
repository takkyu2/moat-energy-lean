module

public import Moat.OffsetOverlap

/-! # Cyclic splitting of the trimer square for two disjoint responses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open TripleSquare

theorem cycle (Q : Site L) (F : Site L → Site L → Site L → ℝ) :
    (∑ P, ∑ K, F K (Q-P-K) P) = ∑ P, ∑ K, F P K (Q-P-K) := by
  rw [sum_comm]
  refine sum_congr rfl fun K _ => Fintype.sum_equiv (Equiv.subLeft (Q-K)) _ _ fun P => ?_
  rw [Equiv.subLeft_apply,sub_sub_cancel,show Q-P-K = Q-K-P by abel]

def orbit (z f d : Site L → ℝ) (p k l : Site L) :=
  (z p^2 + (mix (z p) (z k) (f l) + 2*f p*f l)) / (d p + d k + d l)

omit [NeZero L] in
theorem orbit_sum (z f d : Site L → ℝ) (hz : ∀ p, z p*f p = 0) (Q p k : Site L) :
    (legs Q (z+f) p k)^2 / legs Q d p k =
      orbit z f d p k (Q-p-k) + orbit z f d k (Q-p-k) p + orbit z f d (Q-p-k) p k := by
  let l := Q-p-k
  change ((z p+f p)+(z k+f k)+(z l+f l))^2 / (d p+d k+d l) =
    orbit z f d p k l + orbit z f d k l p + orbit z f d l p k
  simp only [orbit,mix]
  rw [show d k + d l + d p = d p+d k+d l by ring,
    show d l + d p + d k = d p+d k+d l by ring,←add_div,←add_div]
  congr 1
  linear_combination 2*hz p + 2*hz k + 2*hz l

theorem disjoint_cost (z f d : Site L → ℝ) (hz : ∀ p, z p*f p = 0) (Q : Site L) :
    dualCost Q d (z+f) =
      (∑ P, ∑ K, orbit z f d P K (Q-P-K))/2 := by
  rw [dualCost,sum_comm]
  simp_rw [orbit_sum z f d hz,sum_add_distrib]
  have hh := cycle Q (fun p k l => orbit z f d k l p)
  rw [hh,cycle Q (orbit z f d)]
  ring

end Offset
end Moat
