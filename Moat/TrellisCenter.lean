module

public import Moat.TrellisFar
public import Moat.PatchCenter

/-! # Central charge retaining the square root of the small radial fraction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {h E G : ℝ}
open Moat.Cloud

open Moat.Patchwork
variable {u τ T K ρ P Q X Y₁ : ℝ} {j m n : ℕ}
variable {I : Type} [Fintype I] {f : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}
local notation "𝑭" => couple f w
local notation "𝑪" => slope d X Y₁
local notation "𝑫" => (budget α B / d)
local notation "𝒕" => (4^n*τ)
local notation "𝒥" => (source (couple f w))
local notation "𝒜" => (target α (slope d X Y₁) h (couple f w))
local notation "𝒲" => (placed α (slope d X Y₁) u (couple f w) 8)
local notation "𝑉" => volume L

structure Widths (L : ℕ) (h u τ a b d : ℝ) (j n m : ℕ) : Prop where
  start : 0 < h
  mesh : 1 ≤ h*L
  small : h ≤ u
  drift : 14*u ≤ τ
  align : 4^j*h = τ
  core : τ ≤ a
  thin : 0 < b
  fine : 1 ≤ b*L
  narrow : b ≤ a
  central : 4*a ≤ 4^n*τ
  edge : 4^n*τ ≤ d
  outer : 3 ≤ 4^m*τ

namespace Widths
variable (s : Widths L h u τ a b d j n m)
include s
theorem u_pos : 0 < u := s.start.trans_le s.small
theorem reach : u ≤ τ := by linarith only [s.u_pos,s.drift]
theorem pos : 0 < τ := s.u_pos.trans_le s.reach
theorem a_pos : 0 < a := s.pos.trans_le s.core
theorem base : τ ≤ 4^n*τ := by linarith only [s.central,s.core,s.a_pos]
theorem a_le : a ≤ d := by linarith only [s.a_pos,s.central,s.edge]
theorem a_small (hd : d ≤ 1/100) : a ≤ 1/20 := by linarith only [s.a_le,hd]
theorem blur (hd : d ≤ 1/100) : u ≤ 1/20 := s.reach.trans (s.core.trans (s.a_small hd))
theorem inside : h ≤ τ := s.small.trans s.reach
theorem sky : 3 ≤ 4^m*a := s.outer.trans (mul_le_mul_of_nonneg_left s.core (by positivity))
end Widths

def baseCost (L : ℕ) (α B K E d T : ℝ) :=
  Patchwork.total α B K * √(volume L) * (√(T/d)+E/d)

theorem base_pos (L : ℕ) (α T : ℝ) (hB : 0 ≤ B) (hK : 1 ≤ K) (hd : 0 < d) (hE : 0 ≤ E) :
    0 ≤ baseCost L α B K E d T := by
  have := Patchwork.total_pos α hB hK
  unfold baseCost
  positivity

variable (hf : ∀ o, Packet d r X P B (f o)) (hw : ∀ o, Packet d r Y₁ Q B (w o))
    (he : Ends α η A f w) (hK : 1 ≤ K) (hdr : d ≤ r) (hr : r ≤ K^2*d) (hd : d ≤ 1/100)
    (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (p₀ : Widths L h u τ a b d j n m) (hψ : State .hard N ψ)
include hf hw he hK hdr hr hd hm hE hn p₀ hψ

theorem center (ht : h ≤ t) (ht₀ : t ≤ 𝒕) :
    Side.Charged (bundle ψ M (𝒥-𝒜)) ψ (shell L t) (baseCost L α B K E d 𝒕 * t) := by
  have h₁ := (hf false).scale
  have h₂ := Patchwork.total_pos α (hf false).nonneg hK
  have h₃ := p₀.start.trans_le ht
  refine (bottom hf hw he hK hdr hr hd hm hE hn p₀.start p₀.mesh hψ ht
    (ht₀.trans p₀.edge)).increase ?_
  rw [baseCost,mul_right_comm _ t]
  gcongr

theorem inner :
    |level (bundle ψ M (𝒥-𝒜)) τ| ≤
      baseCost L α B K E d 𝒕*h*√N + 8*baseCost L α B K E d 𝒕*(√j*√(kinetic ψ)) := by
  have hs := gap_sym (source_sym (paired hf hw he) M ψ) (target_sym α 𝑪 h 𝑭 M ψ)
  have hp := base_pos L α 𝒕 (hf false).nonneg hK (hf false).scale hE
  conv_lhs => rw [←p₀.align]
  refine Glide.below hψ p₀.start hp hs ?_
  intro i hi
  exact center hf hw he hK hdr hr hd hm hE hn p₀ hψ
    (le_mul_of_one_le_left p₀.start.le (one_le_pow₀ (by norm_num)))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) p₀.start.le).trans
      (p₀.align.le.trans p₀.base))

end Trellis
end Moat
