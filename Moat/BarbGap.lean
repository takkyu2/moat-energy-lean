module

public import Moat.BarbTag

/-! # Bounding the discarded endpoint sources by a single cyclic cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Barb

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

open Offset Gauge TripleSquare

local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓩" => zed α B w
local notation "𝜺" => endpointAt w d
local notation "𝓢" => source α B w d
local notation "𝓖" => legs 𝑺 𝑫
variable {A a₁₀ : ℝ} {T : Duet.Kernel L}

def single (α B w : ℝ) (d : Momentum → ℝ) (p k l : Site L) :=
  let g := TripleSquare.dispersion (Tiles.mass w (L:=L))
  (endpointAt w d l * (gate α B w p k-1))^2 / (g p + g k + g l)

def loss (α B w : ℝ) (d : Momentum → ℝ) (j p : Site L) :=
  (endpoint w d j*(gate α B w p (other p j)-1))^2/Offset.energy w j p

omit [NeZero L] in
theorem one (α B w : ℝ) (d : Momentum → ℝ) (p k : Site L) :
    (numerator α B w d p k - legs 𝑺 (source α B w d) p k)^2 /
        legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p k ≤
      3*(single α B w d p k (𝑺-p-k) + single α B w d k (𝑺-p-k) p +
        single α B w d (𝑺-p-k) p k) := by
  let l := 𝑺-p-k
  let g : Site L → ℝ := TripleSquare.dispersion (Tiles.mass w)
  have hp (p : Site L) : 0 ≤ g p := by
    unfold g TripleSquare.dispersion Tiles.mass cost J; positivity
  have hh (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have he : numerator α B w d p k - legs 𝑺 (source α B w d) p k =
      endpointAt w d l * (gate α B w p k-1) + endpointAt w d p * (gate α B w k l-1) +
      endpointAt w d k * (gate α B w l p-1) := by
    simp only [numerator,source,legs,Pi.add_apply,l,gate]
    ring
  rw [he]
  simp only [single,legs]
  change _ / (g p+g k+g l) ≤ 3 * (_/(g p+g k+g l)+_/(g k+g l+g p)+_/(g l+g p+g k))
  rw [show g k+g l+g p = g p+g k+g l by ring,show g l+g p+g k = g p+g k+g l by ring,
    ←add_div,←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (hh ..) (add_nonneg (add_nonneg (hp _) (hp _)) (hp _))

theorem reduction (α B w : ℝ) (d : Momentum → ℝ) :
    (∑ p : Site L, ∑ k, (numerator α B w d p k - legs 𝑺 (source α B w d) p k)^2 /
        legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p k) ≤
      9*(∑ p : Site L, ∑ k, single α B w d p k (𝑺-p-k)) := by
  refine (sum_le_sum fun p _ => sum_le_sum fun k _ => one α B w d p k).trans_eq ?_
  simp only [←mul_sum,sum_add_distrib]
  have hh := cycle 𝑺 (fun p k l => single α B w d k l p)
  rw [hh,cycle 𝑺 (single α B w d)]
  ring

theorem index (hw : 0 < w) (α B : ℝ) (d : Momentum → ℝ) :
    (∑ p : Site L, ∑ k, single α B w d p k (𝑺-p-k)) =
      (∑ j : Site L, ∑ p, loss α B w d j p)/w^2 := by
  rw [sum_comm (f:=fun j p : Site L => loss α B w d j p),Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [←other_sum p (fun k => single α B w d p k (𝑺-p-k)),Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  have he := energy_eq hw j p
  rw [legs,show 𝑺-p-other p j = 𝑺+j by unfold other;abel] at he
  simp only [single,he,show 𝑺-p-other p j = 𝑺+j by unfold other;abel,endpointAt,
    add_sub_cancel_left,loss,div_div,mul_comm (w^2)]

end Barb
end Moat
