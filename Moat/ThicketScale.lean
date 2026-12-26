module

public import Moat.ThicketWide
public import Moat.LadderSelect

/-! # Scale conditions for all the selected radii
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

structure Scale (L j : ℕ) (h r d w v α : ℝ) : Prop where
  pos : 0 < h
  mesh : 1 ≤ h*L
  stop : 3 ≤ 4^j*h
  low : h ≤ r*d
  factor : 10^50*r ≤ d
  square : r^2 ≤ d^3
  wpos : 0 < w
  span : w ≤ r
  thin : w ≤ d^2
  compat : r^2*d ≤ w^2
  outer : w*√α ≤ v

omit [NeZero L] in
theorem Scale.rpos (e : Scale L j h r d w v α) : 0 < r := e.wpos.trans_le e.span
omit [NeZero L] in
theorem Scale.dpos (e : Scale L j h r d w v α) : 0 < d := by linarith only [e.rpos,e.factor]

omit [NeZero L] in
theorem Scale.lowest (e : Scale L j h r d w v α) (hd : d ≤ τ) : r*d ≤ selected r w τ := by
  have hw := e.wpos
  have hr := e.rpos
  have hp := e.dpos
  have ht := hp.trans_le hd
  refine le_min (mul_le_mul_of_nonneg_left hd hr.le) ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt ht.le]
  linarith only [mul_le_mul_of_nonneg_right e.compat hp.le,
    mul_le_mul_of_nonneg_left hd (sq_nonneg w)]

omit [NeZero L] in
theorem Scale.enough (e : Scale L j h r d w v α) (hd : d ≤ τ) :
    r*w ≤ τ*selected r w τ := by
  have hp := e.dpos
  have hr := e.rpos
  refine (mul_le_mul_of_nonneg_left e.thin hr.le).trans ?_
  exact (le_of_eq (show r*d^2=d*(r*d) by ring)).trans
    (mul_le_mul hd (e.lowest hd) (by positivity) (hp.trans_le hd).le)

omit [NeZero L] in
theorem Scale.slice (e : Scale L j h r d w v α) (hd : d ≤ τ) (ht : τ ≤ 1) :
    Spoke.Slice L h (r*τ) r d τ :=
  ⟨e.pos,e.mesh,e.low.trans (mul_le_mul_of_nonneg_left hd e.rpos.le),le_rfl,e.factor,
    hd,ht,e.dpos.trans_le hd⟩

omit [NeZero L] in
theorem Scale.cover (e : Scale L j h r d w v α) (ht : τ ≤ α) : selected r w τ ≤ v :=
  (min_le_right ..).trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht) e.wpos.le).trans e.outer)

def cost (I : Type) [Fintype I] (ρ a b B : ℝ) (ψ : Wave (Site L))
    (N j : ℕ) (h r d w τ : ℝ) :=
  radial ψ h τ (selected r w τ) + 2*gain I ρ a b B r w τ *
    Canopy.price ψ N j h r d τ (selected r w τ)

end Thicket
end Moat
