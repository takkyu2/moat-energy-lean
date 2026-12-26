module

public import Moat.BristleExterior
public import Moat.BristleAbsolute

/-! # The symmetric trimer with both primary and secondary contacts repaired
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Larch
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}
open Bristle
variable {Z : ℝ} {U T : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝑹" => Barb.reference (2*a) (1/a) w d
local notation "𝑷" => Plume.pair (2*a) (1/a) w 1 t
local notation "𝑭" => Plume.force (2*a) (1/a) w 1 1 d
local notation "𝒆" => Feather.row w (Feather.entry x (2*a) (1/a) w d)
local notation "𝒔" => Bristle.sheet x a w t b d
local notation "𝓗" => rest x a w t b d
local notation "𝓠" => probability x a w
local notation "𝑾" => star x a w 𝓠 𝓗
local notation "𝑨" => Loom.repair w β Z (𝒆 + 𝒔)
local notation "𝒉" => |(t/w)^2/2-log (1/w)| ≤ 1

def repair (x a w t b β Z₀ : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  Loom.repair w β Z₀ (Feather.row w (Feather.entry x (2*a) (1/a) w d) +
    Bristle.sheet x a w t b d) +
  star x a w (probability x a w) (rest x a w t b d)

def kernel (x a w t b β Z₀ : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  Barb.kernel (2*a) (1/a) w d - repair x a w t b β Z₀ d

def defect (a w t b : ℝ) (d : Momentum → ℝ) (T : Duet.Kernel L) (p : Site L) :=
  Duet.marginal T p - 2*Plume.pair (2*a) (1/a) w 1 t p +
    b*Plume.force (2*a) (1/a) w 1 1 d p

local notation "𝑻" => kernel x a w t b β Z d
local notation "𝑼" => repair x a w t b β Z d

theorem repair_sym (x a w t b β Z₀ : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (repair x a w t b β Z₀ d) := by
  have h₁ := Loom.repair_full (L:=L) w β Z₀ (Feather.row w (Feather.entry x (2*a) (1/a) w d) +
    Bristle.sheet x a w t b d)
  have h₂ := Bristle.full (L:=L) x a w (probability x a w) (rest x a w t b d)
  constructor <;> intro p q <;> simp only [repair,Pi.add_apply]
  · rw [h₁.1 p q,h₂.1 p q]
  rw [h₁.2 p q,h₂.2 p q]

theorem symmetric (x a w t b β Z₀ : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (kernel x a w t b β Z₀ d) := by
  have h₁ := Barb.symmetric (L:=L) (2*a) (1/a) w d
  have h₂ := repair_sym (L:=L) x a w t b β Z₀ d
  constructor <;> intro p q <;> simp only [kernel,Pi.sub_apply]
  · rw [h₁.1 p q,h₂.1 p q]
  rw [h₁.2 p q,h₂.2 p q]

theorem account (h : Frame x L a w) (hs : Loom.Space L w β Z)
    (hd : Tame (1/x) d) (p : Site L) :
    defect a w t b d 𝑻 p = -(Loom.side w β Z (𝒆+𝒔) p + Bristle.side x a w 𝓠 𝓗 p) := by
  have he : Duet.marginal 𝑻 p =
      Duet.marginal 𝑲 p - (Duet.marginal 𝑨 p + Duet.marginal 𝑾 p) := by
    simp only [kernel,repair,Duet.marginal,Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib]
  have ht := rest_eq (b:=b) (t:=t) (d:=d) h p
  rw [defect,he,Barb.account h.box h.toScale hd,hs.marginal,
    Bristle.marginal (probability_sum h),Pi.add_apply,Bristle.sheet,add_sub_cancel,Bristle.trace]
  split <;> linear_combination -ht

end Larch
end Moat
