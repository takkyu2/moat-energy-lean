module

public import Moat.Meadow

/-! # Charging changes supported off the four occupied tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


def charge (ψ : Wave (Site L)) (N : ℕ) (δ A h : ℝ) :=
  √(escaped ψ N δ h * (96*A*h*volume L+N))

theorem change (_p : Caps L N δ d A h) (hψ : State .hard N ψ) (hs : Solo T)
    (hf : UnitMask f) (hg : UnitMask g) (he : ∀ k ∈ 𝑬, f k = g k)
    (hm : UnitMask m) (ha : area m ≤ 48*A*h*𝑉) :
    |P ψ T f m-P ψ T g m| ≤ charge ψ N δ A h := by
  rw [←P_sub]
  refine (P_bound hψ.unit hs _ _).trans (sqrt_le_sqrt (mul_le_mul ?_ ?_
    (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (Spectral.mass_nonneg ..))
    (escaped_nonneg hψ δ h)))
  · exact le_sub_iff_add_le.mpr (charge_complement hψ hf hg he)
  linarith only [hm.mass_le hψ,ha]

theorem first (p : Caps L N δ d A h) (hd : d ≤ t) (ht : t ≤ A) :
    area (innerCut L t h) ≤ 48*A*h*𝑉 := by
  have hx := inner_area (p.toScales.pos.trans_le hd) (by linarith [p.bound])
    p.low (p.depth.trans hd) p.fine
  have := volume_pos L
  have := p.low
  exact hx.trans (by gcongr)

theorem second (p : Caps L N δ d A h) :
    UnitMask 𝑌 ∧ area 𝑌 ≤ 48*A*h*𝑉 := by
  rw [←Reed.turn_cap]
  exact ⟨fun k => inner_unit L d h (turn L k),
    (Canopy.area_turn true 𝑋).trans_le (first p le_rfl (by linarith only [p.wide,p.toScales.pos]))⟩

theorem move (p : Caps L N δ d A h) (hψ : State .hard N ψ) (hs : Solo T)
    (hd : d ≤ t) (ht : t ≤ A) (hu : d ≤ u) (hu' : u ≤ A) :
    |Bridge.mixed ψ T t u h - P ψ T (innerCut L t h) 𝑌| ≤ charge ψ N δ A h := by
  rw [Bridge.mixed,P_swap ψ T (innerCut L t h),P_swap ψ T (innerCut L t h)]
  exact change p hψ hs (outer_unit L u h) (second p).1 (far_eq p hu hu')
    (inner_unit L t h) (first p hd ht)

end Meadow
end Moat
