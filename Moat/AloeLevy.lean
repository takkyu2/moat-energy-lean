module

public import Moat.AloeStrip
public import Moat.AloeLinear

/-! # A strip costs the integrable pair exchange levy plus the diagonal of the endpoint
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

omit [NeZero L] in
theorem floor (hw : 0 < w) (k v : 𝑲) (hk : height k ≤ R*w) :
    1 ≤ (1+R)^2*(tax w v*Track.weight w k) := by
  have hn := height_nonneg k
  have he : tax w k ≤ (1+R)^2 := by
    unfold tax
    refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hw).mpr ?_) _
    linarith only [hk]
  rw [←mul_assoc]
  refine (PairLog.dual hw k).symm.le.trans (mul_le_mul_of_nonneg_right ?_ (Track.weight_pos ..))
  exact he.trans (le_mul_of_one_le_right (sq_nonneg _) (tax_one hw _))

theorem levy (hw : 0 < w) (hm : ∀ k u, |m k u| ≤ 1) (U : 𝑲 → 𝑲 → E) :
    𝑩 (triple (𝕆 U)) ≤ 9*(1+R)^2*(𝑳*Lime.levy σ w U) := by
  have hv := volume_pos L
  rw [Lime.levy,←mul_assoc 𝑳,show 𝑳*𝑐=1 by field_simp,one_mul]
  exact price (g:=fun k v => tax w v*Track.weight w k) (sq_nonneg (1+R))
    (fun _ _ => mul_nonneg (tax_nonneg ..) (Track.weight_pos ..)) (floor hw) hm U σ

theorem diag (hm : ∀ k u, |m k u| ≤ 1) (W : 𝑲 → 𝑲 → E) :
    localBill σ t (triple (𝕆 W)) ≤ 9*(𝑳*Lime.diagonal σ W) := by
  have hv := volume_pos L
  rw [Lime.diagonal,←mul_assoc 𝑳,show 𝑳*𝑐=1 by field_simp,one_mul]
  simpa only [total,row,one_mul,mul_one] using price (g:=fun _ _ => 1) (t:=t) zero_le_one
    (fun _ _ => zero_le_one) (fun _ _ _ => by norm_num) hm W σ

def pairCost (R w σ : ℝ) (U W : 𝑲 → 𝑲 → E) :=
  18*((1+R)^2*Lime.levy σ w U+Lime.diagonal σ W)

theorem both (hw : 0 < w) (hm : ∀ k u, |m k u| ≤ 1) :
    𝑩 𝖋 ≤ (4*n)^2 * 𝑳 * pairCost R w σ U W := by
  refine (split U W).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (levy hw hm U) zero_le_two)
    (mul_le_mul_of_nonneg_left (diag hm W) zero_le_two)) (sq_nonneg _)).trans_eq ?_
  unfold pairCost
  ring

theorem diff (hw : 0 < w) (hm : ∀ k u, |m k u| ≤ 1) :
    𝑩 (𝖋-𝖌) ≤ (4*n)^2 * 𝑳 * pairCost R w σ (U-V) (W-Z) := by
  rw [sub]
  exact both hw hm

end Aloe
end Moat
