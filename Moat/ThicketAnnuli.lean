module

public import Moat.ThicketCost

/-! # Exact doubled annular decomposition in either orientation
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

def edge (L : ℕ) [NeZero L] (o : Bool) (d t : ℝ) := outerCut L d t ∘ Shear.turn o

theorem centered (hz : Plateau.Window r s ξ 𝒵) (ψ : Wave (Site L)) (T : Tag L) :
    Bridge.Centered ψ (Sieve.mask 𝜎 T) (s+16*r) := by
  intro k l he
  rw [Sieve.atom] at he
  have hu : gap (k+l) 0 ≤ 3*(s+16*r) :=
    le_of_not_gt fun hn => left_ne_zero_of_mul he ((Plateau.values hz).2.2 _ hn)
  linarith only [hu,hz.wide,hz.frame.1]

theorem turn_center (hc : Bridge.Centered ψ T s) (o : Bool) (k l : Site L)
    (he : Spectral.atom ψ T k l ≠ 0) :
    gap (Shear.turn o k + Shear.turn o l) 0 ≤ 18*s := by
  rw [←Shear.turn_add,show (0:Site L) = Shear.turn o 0 by cases o <;> rfl,Shear.turn_gap]
  exact hc k l he

theorem partition (p : Grid d α n) (hc : Bridge.Centered ψ T s) (hr : 100*s ≤ 8*d)
    (o : Bool) (b t : ℝ) :
    P ψ T (edge L o d t - edge L o (α/8) t) (edge L o b t) =
      ∑ i : Fin n, bandPair ψ T o b (Fan.width d i) t := by
  simp only [bandPair,P,bill,rank]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases ha : Spectral.atom ψ T k l = 0
  · simp [ha]
  by_cases hk : Shear.turn o k ∈ shell L t
  · by_cases hl : Shear.turn o l ∈ shell L t
    · simp only [edge,Function.comp_apply,Pi.sub_apply,outerCut,Fan.leg,peer,cut,hk,hl,↓reduceIte]
      have h : far d (Shear.turn o k)-far (α/8) (Shear.turn o k) =
          ∑ i : Fin n, Fan.band (Fan.width d i) (Shear.turn o k) := by
        rw [p.total,far,far,show 8*(α/8)=α by ring]
        ring
      rw [h,sum_mul,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hu : Fan.band (Fan.width d i) (Shear.turn o k) = 0
      · simp [hu]
      rw [companion (width_pos p.pos _) (hr.trans (width_base p.pos _)) hu
        (turn_center hc o k l ha)]
    simp [edge,outerCut,peer,cut,hl]
  simp [edge,outerCut,Fan.leg,cut,hk]

def diagonal (ψ : Wave (Site L)) (T : Tag L) (o : Bool) (d t : ℝ) :=
  P ψ T (edge L o d t) (edge L o d t)

theorem difference (p : Grid d α n) (hc : Bridge.Centered ψ T s) (hr : 100*s ≤ 8*d)
    (o : Bool) (t : ℝ) :
    diagonal ψ T o d t - diagonal ψ T o (α/8) t =
      ∑ e, ∑ i : Fin n, bandPair ψ T o (cutoff d α e) (Fan.width d i) t := by
  rw [Fintype.sum_bool,←partition p hc hr,←partition p hc hr]
  simp only [cutoff,↓reduceIte,P_sub,diagonal,Bool.false_eq_true]
  rw [P_swap ψ T (edge L o d t) (edge L o (α/8) t)]
  ring

end Thicket
end Moat
