module

public import Moat.ThicketScale

/-! # Extending the bound on one selected band back to the common radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Thicket
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

open Moat.Mirror
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {U : Tag L}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => list 𝒵 𝒴 𝒲 d α r w n

theorem arc (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (sc : Scale L j h r d w v α)
    (p : Grid d α n) (hl : Screen.Limited (joint ρ T₁) 8)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (o e : Bool) (i : Fin n) :
    |bandPair ψ (Sieve.mask 𝜎 (joint ρ T₁)) o (cutoff d α e) (Fan.width d i) r| ≤
      cost I ρ a b B (Canopy.look o ψ) N j h r d w (Fan.width d i) := by
  have hd : d ≤ Fan.width d i := by linarith only [width_base p.pos i,p.pos]
  have ht := sc.low.trans (sc.lowest hd)
  have hu := sc.pos.trans_le ht
  have hm := small hz hW hB hρ ha hb hψ he sc.stop p sc.square hi hT eq o e i rfl
    (sc.slice hd ((p.last i).trans (by linarith [p.small]))) ht (sc.cover (p.last i))
  have hg : Screen.Limited (Sieve.mask 𝜎 (joint ρ T₁)) 16 := by
    convert gate hl hz using 1
    norm_num
  have hc := change hψ hg o (cutoff d α e) sc.pos hu
    ((Ladder.selected_small sc.wpos ((p.last i).trans (by linarith [p.small])) r).trans sc.span)
    (by linarith only [sc.factor,sc.rpos,hd] : r ≤ Fan.width d i)
    (sc.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hc)).trans (add_le_add le_rfl hm)

end Thicket
end Moat
