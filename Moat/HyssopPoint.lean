module

public import Moat.HyssopGate

/-! # Pointwise errors relative to the signed model
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hyssop
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
open Contour LZ Tiles Moat.Balsa Moat.Tansy Moat.Quill Moat.Flax
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Finset (Site L)} {n ε x C w α B θ a e b H r : ℝ}
    {k l v P q ζ : Site L} {o i : Bool} {z : Size}
    {Y : Bool → Site L → E} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝑉" => volume L
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (C*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝑯" => (z.w/n*𝑉)
set_option exponentiation.threshold 5000

local notation "𝑰" => (ideal z.w n φ Y)
local notation "𝒇" => (displacement 𝒳 8 z.w φ)
local notation "𝒔" => (screen 𝒳 8 𝑩 𝑼)
local notation "𝒅" => (Hyssop.weight z.w φ)
local notation "𝒈" => (Hyssop.gate z C φ)
local notation "𝒓" => (Tansy.view 𝒳 Z 8 T)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝖒" => ((2*n:ℝ):ℂ)

theorem expand (P q : Site L) :
    𝖓 • 𝔇 P q = ∑ o, (𝒈 P q o:ℂ) • (𝖒 • 𝒓 o (P+q)) := by
  rw [Tansy.added,smul_smul,←Complex.ofReal_mul,show 4*n*(1/2)=2*n by ring]
  simp only [gate,Complex.ofReal_sum,sum_smul,smul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_
  exact smul_comm ..

theorem model (hn : 0 < n) (hd : Offset.Tame C φ) (w : ℝ) (P q : Site L) :
    (4*n)^2 * ‖ideal w n φ Y P q‖^2 ≤ 2*C^2 * ∑ o, ‖fourier (Y o) (P+q)‖^2 := by
  rw [←Coral.mul_norm_sq,scaled hn]
  refine (Lagoon.dual _ _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum (s:=univ) (fun o _ =>
    sq_le_sq.mpr ((Tansy.bounded hd w o (sign o (P+q)) P).trans (le_abs_self C)))).trans_eq ?_
  simp

set_option maxHeartbeats 500000 in
theorem point (s : Mesh L z) (hd : Offset.Tame C φ) (hn : 0 < n)
    (P q : Site L)
    (he : ∀ o, fourier (Y o) (P+q) ≠ 0 → |𝒈 P q o - 𝒅 P (P+q) o| ≤ 2*𝜂) :
    (4*n)^2*‖(𝔇-𝑰) P q‖^2 ≤
      2*(2*(2*C)^2 * (∑ o, ‖𝖒 • 𝒓 o (P+q)-fourier (Y o) (P+q)‖^2) +
        2*(2*𝜂)^2 * ∑ o, ‖fourier (Y o) (P+q)‖^2) := by
  rw [←Coral.mul_norm_sq,Pi.sub_apply,Pi.sub_apply,smul_sub,expand,scaled hn]
  let u := fun o => 𝖒 • 𝒓 o (P+q)-fourier (Y o) (P+q)
  have hh : (∑ o, (𝒈 P q o:ℂ) • (𝖒 • 𝒓 o (P+q))) =
      (∑ o, (𝒈 P q o:ℂ) • u o) + Lagoon.combine (𝒈 P q) Y (P+q) := by
    simp only [u,smul_sub,Lagoon.combine,sum_sub_distrib,sub_add_cancel]
  rw [hh,add_sub_assoc]
  refine (Coral.sq_add _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add ?_ (Lagoon.compare _ _ _ _ he)) (by norm_num))
  refine (Lagoon.dual _ u).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact (sum_le_sum fun o _ =>
    sq_le_sq.mpr ((Hyssop.bound s hd P q o).trans (le_abs_self _))).trans_eq (by simp)

end Hyssop
end Moat
