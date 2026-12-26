module

public import Moat.CottonResult

/-! # No logarithmic penalty for testing either member of a pair in the low strip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aloe
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k u v l q P : Site L}
    {r w a b c σ t τ e δ α B D C R M n : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W Z : Site L → Site L → E} {F G H I J : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝑲" => Site L
local notation "𝒑" => propagator σ k u v
local notation "𝒔" => sumSq k u v
set_option maxHeartbeats 800000


open Moat.Cotton
variable {g : Site L → Site L → ℝ}
local notation "𝕆" => Flux.outgoing m
local notation "𝑩" => localBill σ (R*w)
local notation "𝑳" => (𝑉^2/2)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝑴" => (PairLog.contact 1)
local notation "𝖋" => (𝖓 • triple (𝕆 (U+W)))
local notation "𝖌" => (𝖓 • triple (𝕆 (V+Z)))

def row (σ : ℝ) (g : 𝑲 → 𝑲 → ℝ) (U : 𝑲 → 𝑲 → E) (k u v : 𝑲) :=
  g k v*‖U (k+u) v‖^2*propagator σ k u v

theorem three (hw : 0 ≤ B) (hg : ∀ k v, 0 ≤ g k v)
    (hl : ∀ k v, height k ≤ t → 1 ≤ B*g k v)
    (hm : ∀ k u, |m k u| ≤ 1) (U : 𝑲 → 𝑲 → E) (σ : ℝ) (k u v : 𝑲) :
    (if Cotton.strip t k u then propagator σ k u v * ‖triple (𝕆 U) k u v‖^2 else 0) ≤
      3*B*(row σ g U k u v + row σ g U u v k + row σ g U k v u) := by
  have hp := Lime.prop_pos σ k u v
  have he : propagator σ k v u = propagator σ k u v := by
    unfold propagator sumSq
    rw [add_right_comm (height k ^ 2)]
  rw [row,row,row,he,prop_rotate σ k u v,←add_mul,←add_mul,←mul_assoc]
  split
  next h =>
    rw [mul_comm (propagator ..)]
    apply mul_le_mul_of_nonneg_right _ hp
    refine (triangle_three ..).trans ?_
    rw [mul_assoc, mul_add B,mul_add B]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have ha (x y z : 𝑲) (hh : height x ≤ t) :
        ‖𝕆 U x y z‖^2 ≤ B*(g x z * ‖U (x+y) z‖^2) := by
      rw [←mul_assoc]
      exact (pow_le_pow_left₀ (norm_nonneg _) (Flux.contract hm U x y z) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (hl _ _ hh))
    refine add_le_add (add_le_add (ha _ _ _ h.1) (ha _ _ _ h.2)) ?_
    rw [←mul_assoc,add_comm k v]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Flux.contract hm U v k u) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (hl _ _ h.1))
  have hv := hg k v
  have hk := hg u k
  have := hg k u
  positivity

theorem price (hw : 0 ≤ B) (hg : ∀ k v, 0 ≤ g k v)
    (hl : ∀ k v, height k ≤ t → 1 ≤ B*g k v)
    (hm : ∀ k u, |m k u| ≤ 1) (U : 𝑲 → 𝑲 → E) (σ : ℝ) :
    localBill σ t (triple (𝕆 U)) ≤ 9*B*total (row σ g U) := by
  let A := row σ g U
  have he : total (fun k u v => A k v u) = total A := by
    exact sum_congr rfl fun k _ => sum_comm
  have hh := rotate_three A
  refine le_trans (b:=total (fun k u v => 3*B*(A k u v + A u v k + A k v u))) ?_ ?_
  · exact sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ =>
      three hw hg hl hm U σ k u v
  change _ ≤ 9*B*total A
  unfold total at *
  simp only [←mul_sum,sum_add_distrib]
  rw [he,hh]
  exact le_of_eq (by ring)

end Aloe
end Moat
