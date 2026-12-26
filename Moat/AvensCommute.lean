module

public import Moat.AvensVector

/-! # The local directional gate commutes with an independent private color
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

theorem move {K : Type} [Fintype K] {G : K → X → ℂ} (h : Apart B G)
    (ha : 0 < a) (v : 𝑿) :
    occ G (resolve B ha v) = resolve B ha (occ G v) := by
  apply denom_injective B ha
  rw [solution,denom_apply,Mimosa.commute h,←map_smul,←map_add,←denom_apply,solution]

theorem through (h : Apart B C) (ha : 0 < a) (o : Bool) (v : 𝑿) :
    Mimosa.focus B ha o (resolve C ha v) = resolve C ha (Mimosa.focus B ha o v) := by
  have hh : resolve B ha (resolve C ha v) = resolve C ha (resolve B ha v) := by
    apply denom_injective B ha
    rw [solution,denom_apply,move h.flip ha,←map_smul,←map_add,←denom_apply,solution]
  simp only [Mimosa.focus,LinearMap.comp_apply,hh]
  exact move (fun i j => h.flip i (o,j)) ha _

theorem commute (h : Apart B C) (ha : 0 < a) (o : Bool) (i : Bool × J) (v : 𝑿) :
    Mimosa.focus B ha o (arm C ha i v) = arm C ha i (Mimosa.focus B ha o v) := by
  have hs : Apart (branch B o) C := fun j u => h (o,j) u
  have he (w : 𝑿) : lower (C i) (Mimosa.focus B ha o w) = Mimosa.focus B ha o (lower (C i) w) := by
    simp only [Mimosa.focus,LinearMap.comp_apply,hs.lower,resolve_comm B _ ha (h.flip i)]
  simp only [arm,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,←through h,he]

def residual (B : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) : Module.End ℂ 𝑿 :=
  LinearMap.id - (2:ℂ) • Mimosa.focus B ha o

theorem residual_apply (B : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (v : 𝑿) :
    residual B ha o v = v-(2:ℂ) • Mimosa.focus B ha o v := rfl

theorem pass (h : Apart B C) (ha : 0 < a) (o : Bool) (i : Bool × J) (v : 𝑿) :
    residual B ha o (arm C ha i v) = arm C ha i (residual B ha o v) := by
  rw [residual_apply,commute h,residual_apply,map_sub,map_smul]

end Avens
end Moat
