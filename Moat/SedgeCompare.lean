module

public import Moat.SedgeShield

/-! # Compare the protected creation to a scalar multiple of the incoming narrow cell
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

def discrepancy (B : J → 𝑲 → ℝ) (P : Bool × J → 𝑲 → ℝ) (o : Bool) (b : ℝ)
    (j : J) (k : 𝑲) := B j k - b*P (o,j) k

omit [Fintype J] in
theorem port_diff (r : ℝ) (i : I) (B : J → 𝑲 → ℝ) (P : Bool × J → 𝑲 → ℝ)
    (o : Bool) (b : ℝ) (x : 𝑲) :
    Receiver.port r i (discrepancy B P o b) x =
      Receiver.port r i B x - Myrtle.scaled b (branch (Receiver.port r i P x) o) := by
  funext j z
  simp only [Receiver.port,Mirror.privateMode,Color.paint,Pi.sub_apply,Myrtle.scaled,
    branch,scale,Spectral.packet,discrepancy,Complex.ofReal_sub,Complex.ofReal_mul,
    sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  split_ifs <;> simp only [zero_div,mul_zero,sub_zero,sub_div,mul_div_assoc]

theorem identity (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (B : J → X → ℂ) (b : ℝ) (v : 𝑿) :
    give P ha o B v = give P ha o (B-Myrtle.scaled b (branch P o)) v +
      (b:ℂ) • (√a:ℂ) • (v-Avens.residual P ha o v) := by
  rw [sub,←recover]
  have hh : give P ha o (Myrtle.scaled b (branch P o)) v =
      (b:ℂ) • give P ha o (branch P o) v := by
    simp only [give_apply,Myrtle.scaled,raise_scale,smul_sum]
  rw [hh,sub_add_cancel]

theorem contraction (G : I → X → ℂ) (v : 𝑿) : ‖Aspen.shield G v‖^2 ≤ ‖v‖^2 :=
  (Myrtle.contract _ _).trans (Myrtle.contract _ _)

theorem compare (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (B : J → X → ℂ) (hb : b^2 ≤ 1) (G : I → X → ℂ) (v : 𝑿) :
    ‖Aspen.shield G (give P ha o B v) - (b:ℂ) • (√a:ℂ) • v‖^2 ≤
      2*‖give P ha o (B-Myrtle.scaled b (branch P o)) v‖^2 +
        4*a*(‖Aspen.shield G v-v‖^2 + ‖Avens.residual P ha o v‖^2) := by
  let D := give P ha o (B-Myrtle.scaled b (branch P o)) v
  let R := Avens.residual P ha o v
  have he : Aspen.shield G (give P ha o B v) - (b:ℂ) • (√a:ℂ) • v =
      Aspen.shield G D + (b:ℂ) • (√a:ℂ) • ((Aspen.shield G v-v)+ -Aspen.shield G R) := by
    rw [identity P ha o B b v]
    dsimp only [Aspen.shield,D,R]
    simp only [map_add,map_smul,map_sub,smul_add,smul_sub,smul_neg]
    abel
  rw [he]
  refine (Skein.add_le ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (contraction G D) (by norm_num)) ?_)
  rw [norm_smul,mul_pow,norm_smul,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq_sqrt ha.le]
  have h₁ := Skein.add_le (Aspen.shield G v-v) (-Aspen.shield G R)
  rw [norm_neg] at h₁
  have h₂ := contraction G R
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mul_nonneg ha.le (sq_nonneg ‖(Aspen.shield G v-v)+ -Aspen.shield G R‖)) hb)
    (by norm_num : (0:ℝ) ≤ 2)
  refine h₃.trans ?_
  change _ ≤ 4*a*(‖Aspen.shield G v-v‖^2 + ‖R‖^2)
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ ha.le]

end Sedge
end Moat
