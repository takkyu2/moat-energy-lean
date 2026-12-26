module

public import Moat.SedgeReturn
public import Moat.AspenField
public import Moat.LinenMove

/-! # Protect the annihilated column before returning one private momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sedge
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Mimosa
variable {X J M : Type} [Fintype X] [Fintype J] [Fintype M]
    {P Q : Bool × J → X → ℂ} {B C : J → X → ℂ}
    {g : X → ℂ} {v w : Wave X} {a b e : ℝ} {o : Bool}
local notation "𝑿" => Wave X
set_option maxHeartbeats 900000

open Moat.Skein (raw single pair)
open Moat.Verbena (triple)
open Moat.Aegis (crop)
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I] {r d t : ℝ} {S : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝓦" => Wave (Mirror.Space I (Site L))
local notation "𝑯" => Aegis.main I r S

def stack (P : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (η : 𝑲 → M → 𝑿) (x : 𝑲) (j : M × J) :=
  Mimosa.arm (P x) ha (o,j.2) (η x j.1)

def back (P : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (η : 𝑲 → M → 𝑿) (B : 𝑲 → J → X → ℂ) (x : 𝑲) (m : M) :=
  give (P x) ha o (B x) (η x m)

theorem stack_le (P : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (η : 𝑲 → M → 𝑿) : raw (stack P ha o η) ≤ raw η := by
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun m _ => branch_le (P x) ha o (η x m)

theorem shield_comm {G : J → X → ℂ} {f : X → ℂ} (hf : ∀ j, overlap f (G j) = 0)
    (v : 𝑿) : raise f (Aspen.shield G v) = Aspen.shield G (raise f v) := by
  rw [Aspen.shield,raise_resolve _ one_pos hf,raise_resolve _ one_pos hf]
  rfl

omit [Fintype J] in
theorem private_comm (r d t : ℝ) (i : I) (S : Finset 𝑲) (p : J → 𝑲 → ℝ) (x : 𝑲)
    (j : J) (v : 𝓦) :
    raise (Receiver.port r i p x j) (Aspen.shield (Myrtle.scaled t (crop d x (Aegis.main I r S))) v) =
      Aspen.shield (Myrtle.scaled t (crop d x (Aegis.main I r S))) (raise (Receiver.port r i p x j) v) := by
  apply shield_comm
  intro z
  apply Record.orth_rev
  rw [Myrtle.scaled,overlap_scale,crop,overlap_scale,Receiver.port,
    Aegis.main_outside r S z,mul_zero,mul_zero]

omit [Fintype M] in
theorem returned (r d t : ℝ) (i : I) (S : Finset 𝑲) (f : 𝑲 → ℝ) (A : J → 𝑲 → ℝ)
    (P : 𝑲 → Bool × J → Mirror.Space I 𝑲 → ℂ) (ha : 0 < a) (o : Bool)
    (η : 𝑲 → M → 𝓦) (z : 𝑲) :
    (fun x m => Linen.returned r i f A
      (fun u j => Aspen.protect d t (Aegis.main I r S) (stack P ha o η) u (m,j)) z x) =
        Aspen.protect d t (Aegis.main I r S) (back P ha o η (Receiver.port r i (Linen.take f A z))) := by
  funext x m
  simp only [Linen.returned,Aspen.protect,stack,back,give_apply,private_comm]
  simp only [Aspen.shield,map_sum]

end Sedge
end Moat
