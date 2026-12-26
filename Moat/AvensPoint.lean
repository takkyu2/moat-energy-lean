module

public import Moat.AvensCommute

/-! # Changing the center of the directional gate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Avens
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial Moat.Sieve
variable {L : ℕ} [NeZero L] {x y z k m : Site L} {a b d e r s : ℝ}
    {Z W : Finset (Site L)} {σ : Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝒲" => Axial.window
set_option maxHeartbeats 900000

open Moat.LocalTest Moat.Mimosa
variable {X J : Type} [Fintype X] [Fintype J]
    {P Q : Site L → Bool × J → X → ℂ} {o : Bool} {ha : 0 < a}
local notation "𝑿" => Wave X
set_option maxHeartbeats 1400000

open Moat.Valve
variable {B C : Bool × J → X → ℂ}

theorem align (h : Apart B C) (ha : 0 < a) (o : Bool) (v W : 𝑿) :
    ∑ j, ‖residual B ha o (arm C ha (o,j) v)‖^2 ≤
      2*(∑ j, ‖arm C ha (o,j) (v-(2:ℂ) • W)‖^2) + 8*‖Mimosa.focus B ha o v-W‖^2 := by
  have he : residual B ha o v = (v-(2:ℂ) • W) + (2:ℂ) • (W-Mimosa.focus B ha o v) := by
    rw [residual_apply]
    module
  simp_rw [pass h,he]
  simp only [map_add,map_smul]
  refine (sum_le_sum (s:=univ) fun j _ => Skein.add_le
    (arm C ha (o,j) (v-(2:ℂ) • W)) ((2:ℂ) • arm C ha (o,j) (W-Mimosa.focus B ha o v))).trans ?_
  simp only [norm_smul,Complex.norm_ofNat,mul_pow,sum_add_distrib,←mul_sum]
  rw [norm_sub_rev (Mimosa.focus B ha o v) W]
  linarith only [branch_le C ha o (W-Mimosa.focus B ha o v)]

omit [Fintype X] in
theorem three (x y z w : 𝑿) :
    ‖x-w‖^2 ≤ 2*‖x-y‖^2+4*‖y-z‖^2+4*‖z-w‖^2 := by
  have he := Skein.add_le (x-y) (y-w)
  have hf := Skein.add_le (y-z) (z-w)
  rw [sub_add_sub_cancel] at he hf
  linarith only [he,hf]

theorem point (hp : Parallel B) (h : Apart B C) (ha : 0 < a) (o : Bool) (v u W Z : 𝑿) :
    ∑ j, ‖residual B ha o (arm C ha (o,j) v)‖^2 ≤
      2*(∑ j, ‖arm C ha (o,j) (v-(2:ℂ) • W)‖^2) +
      16*‖v-u‖^2 + 32*‖Mimosa.focus B ha o u-Z‖^2 + 32*‖W-Z‖^2 := by
  have he := three (Mimosa.focus B ha o v) (Mimosa.focus B ha o u) Z W
  rw [← map_sub,norm_sub_rev Z] at he
  linarith only [align h ha o v W,he,focus_le hp ha o (v-u)]

end Avens
end Moat
