module

public import Moat.BarbTag
public import Moat.BarbNear

/-! # Exact primary marginal of the tagged three-body kernel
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

variable (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) (hj : closeToTip x w j)

omit [NeZero L] in
theorem entry (p : Site L) (hj : closeToTip x w j) :
    Feather.entry x α B w d j p =
      (2 * 𝓩 p + endpoint w d j * flag α B w p) / Offset.energy w j p := by
  by_cases hp : Far α B w p
  · rw [Feather.entry,ite_eq_left ⟨hp,hj⟩,Feather.coeff,zed_value hp,flag,ite_eq_left hp,mul_one]
  rw [Feather.entry,ite_eq_right (fun h => hp h.1),zed_zero hp,flag,ite_eq_right hp]
  ring

omit [NeZero L] in
theorem exchange (w : ℝ) (p j : Site L) :
    Offset.energy w j (other p j) = Offset.energy w j p := by
  rw [Offset.energy,Offset.energy,twice,add_comm (Offset.price w (other p j))]

include hL h hd hj

theorem vanishing (p : Site L) :
    endpointAt w d p * gate α B w (𝑺+j) (other p j) = 0 := by
  by_cases he : endpointAt w d p = 0
  · rw [he,zero_mul]
  rw [gate,flag,flag,ite_eq_right (gone hL h hj),ite_eq_right (shifted hL h hd hj he)]
  ring

theorem above (p : Site L) :
    numerator α B w d p (𝑺+j) =
      𝓩 p + 𝓩 (other p j) + endpoint w d j * gate α B w p (other p j) := by
  have hl := vanishing hL h hd hj (other p j)
  rw [twice,gate_comm] at hl
  rw [numerator,legs,show 𝑺-p-(𝑺+j) = other p j by unfold other;abel,
    zed_zero (gone hL h hj),vanishing hL h hd hj,hl,
    show endpointAt w d (𝑺+j) = endpoint w d j by rw [endpointAt,add_sub_cancel_left]]
  ring

theorem component (p : Site L) :
    kernel α B w d p (𝑺+j) =
      (Feather.entry x α B w d j p + Feather.entry x α B w d j (other p j))/(2*w*𝑽^2) := by
  have he := energy_eq h.width j p
  have hh : 𝓖 p (𝑺+j) = w^2*Offset.energy w j p := by
    rw [←he]
    unfold legs
    rw [show 𝑺-p-(𝑺+j) = other p j by unfold other;abel,
      show 𝑺-p-other p j = 𝑺+j by unfold other;abel]
    ring
  have hw := h.width
  rw [kernel,above hL h hd hj,hh,entry p hj,entry _ hj,exchange,gate]
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  field_simp
  ring

theorem marginal :
    Duet.marginal (kernel α B w d) (𝑺+j) =
      Feather.row w (Feather.entry x α B w d) j / 𝑽 := by
  have hv := volume_pos L
  have hw := h.width
  simp only [Duet.marginal,component hL h hd hj,←sum_div,sum_add_distrib,
    rotated_sum,Feather.row,normAvg]
  field_simp
  ring

end Barb
end Moat
