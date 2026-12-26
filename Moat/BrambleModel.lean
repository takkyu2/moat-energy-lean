module

public import Moat.FlaxAxis
public import Moat.FlaxMass
public import Moat.GaugeDiagonal

/-! # Diagonalizing the two carrier axes in the contact norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y
local notation "𝑯" => (w/n*𝑉)
variable {α B x : ℝ}
open Moat.Flax Moat.Gauge Moat.Ribbon
set_option maxHeartbeats 720000
theorem square (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8) (z : Bool → ℝ)
    (ζ : Site L) :
    ‖Lagoon.combine z Y ζ‖^2 = ∑ o, z o ^ 2 * ‖fourier (Y o) ζ‖^2 := by
  by_cases h : fourier (Y true) ζ = 0
  · simp [Lagoon.combine,h,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
  have h' := alone hs hw ht h false (by decide)
  simp [Lagoon.combine,h',norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]

def table (L : ℕ) [NeZero L] (α B w : ℝ) :=
  normAvg w (pick (L:=L) α B w Gauge.contact)

theorem full (α B : ℝ) (hw : 0 < w) (o : Bool) :
    ∑ v : Site L, zed α B w (turn o v)^2 = table L α B w * (w*𝑉) := by
  have he : ∑ v : Site L, zed α B w (turn o v)^2 = ∑ v : Site L, zed α B w v^2 :=
    Fintype.sum_equiv (Equiv.mk (turn o) (turn o) (Fiber.turn_twice o)
      (Fiber.turn_twice o)) _ _ fun _ => rfl
  rw [he,table,normAvg]
  simp_rw [zed_sq]
  rw [div_mul_cancel₀ _ (mul_ne_zero hw.ne' (volume_pos L).ne')]

theorem portion (hp : α ≤ p^6) (hb : 1/p ≤ B) (hw : 0 < w) (hn : 0 < n)
    (hs : Active θ w Y) (hw' : w ≤ 1/4) (ht : θ ≤ 1/8) (v : Site L) :
    Flax.slice n 𝑹 v ≤ ∑ o, zed α B w (turn o v)^2 * ∑ ζ, ‖fourier (Y o) ζ‖^2 := by
  by_cases h : Loam.cut p w v
  · have hh (o : Bool) : zed α B w (turn o v) = target w o v := by
      rw [zed,pick_value (Fiber.far_turn (b:=o) (α:=α) (B:=B) (w:=w) (k:=v)
        ⟨fun i => hp.trans (h.1.1 i),h.1.2.trans (mul_le_mul_of_nonneg_right hb hw.le)⟩)]
      rfl
    simp only [Flax.slice,scaled hn h,square hs hw' ht,hh]
    rw [sum_comm]
    simp only [mul_sum,le_refl]
  simp only [Flax.slice,Flax.model,ite_eq_right h,smul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

end Bramble
end Moat
