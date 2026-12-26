module

public import Moat.BarbEndpoint
public import Moat.LoomAbsolute

/-! # The repaired kernel differs from the target marginal only by two side rows and remote rows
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

local notation "𝑭" => Feather.row w (Feather.entry x α B w d)
local notation "𝑬" => Feather.error L x α B w d
local notation "𝑲" => kernel α B w d
local notation "𝑹" => reference α B w d
variable {β Z : ℝ}

def prepared (x α B w β Z : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  kernel α B w d - Loom.repair w β Z (Feather.row w (Feather.entry x α B w d))

def outside (x α B w : ℝ) (d : Momentum → ℝ) (p : Site L) :=
  if closeToTip x w (p-𝑺) then 0 else Duet.marginal (kernel α B w d) p

theorem ready (x α B w β Z : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (prepared x α B w β Z d) := by
  have h₁ := symmetric (L:=L) α B w d
  have h₂ := Loom.repair_full (L:=L) w β Z (Feather.row w (Feather.entry x α B w d))
  constructor <;> intro p q <;> simp only [prepared,Pi.sub_apply]
  · rw [h₁.1 p q,h₂.1 p q]
  rw [h₁.2 p q,h₂.2 p q]

theorem off (hn : ¬closeToTip x w j) (α B : ℝ) (d : Momentum → ℝ) :
    Feather.row w (Feather.entry x α B w d) j = 0 := by
  simp [Feather.row,Feather.entry,hn,normAvg]

theorem account (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) (p : Site L) :
    Duet.marginal 𝑲 p = outside x α B w d p + 𝑭 (p-𝑺)/𝑽 := by
  rw [outside]
  split
  · rename_i hp
    have he := marginal hL h hd hp
    rw [add_sub_cancel] at he
    rw [zero_add]
    exact he
  rename_i hn
  rw [off hn,zero_div,add_zero]

theorem primary (h : Scale x L α B w) (hs : Loom.Space L w β Z)
    (hd : Tame (1/x) d) (p : Site L) :
    Duet.marginal (prepared x α B w β Z d) p =
      outside x α B w d p - Loom.side w β Z 𝑭 p := by
  have he (T U : Duet.Kernel L) :
      Duet.marginal (T-U) p = Duet.marginal T p - Duet.marginal U p := by
    simp [Duet.marginal,sum_sub_distrib]
  rw [prepared,he,account hs.box h hd,hs.marginal]
  ring

theorem remainder (h : Scale x L α B w) (hs : Loom.Space L w β Z)
    (hd : Tame (1/x) d) :
    Duet.first (Duet.marginal (prepared (L:=L) x α B w β Z d) - outside x α B w d) ≤
      737280*Z^6*(w^3*𝑬) := by
  have he := hs.side 𝑭
  rw [Loom.norm_eq hs.width] at he
  simp only [Duet.first,Pi.sub_apply,primary h hs hd,show ∀ a b : ℝ, a-b-a = -b from fun a b => by ring,neg_sq]
  exact he

end Barb
end Moat
