module

public import Moat.SliceFace
public import Moat.OffsetLoss
public import Moat.Cloud

/-! # Two uniform area estimates for a distinguished leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
open Chords
def near (Q : Site L) (r : ℝ) := univ.filter fun p => gap (p-Q) 0 ≤ r

theorem near_area (hr : 0 < r) (hl : 1 ≤ r*L) (Q : Site L) :
    ((near Q r).card:ℝ) ≤ 144*r^2*𝑽 := by
  refine le_trans ?_ (Track.ball_count 0 hr hl)
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn (fun k => k-Q)
    (fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩)
    (fun i _ j _ he => sub_left_inj.mp he)

theorem strip_area (hh : 0 < H) (hl : 1 ≤ H*L) :
    ((shell L H).card:ℝ) ≤ 32000*4*H*𝑽 := by
  have he : (∑ p ∈ shell L H, (1:ℝ)) ≤ ∑ p : Site L, 4*Track.weight H p := by
    refine (sum_le_sum fun p hp => show 1 ≤ 4*Track.weight H p from ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        mul_nonneg (by norm_num) (Track.weight_pos ..)))
    have hx : height p ≤ H := mem_shell.mp hp
    have ht := height_nonneg p
    have hs : 1/2 ≤ H/(H+height p) := by
      rw [le_div_iff₀ (by positivity)];linarith only [hx]
    rw [Track.weight]
    linarith only [pow_le_pow_left₀ (by norm_num) hs 2]
  rw [←mul_sum] at he
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    he.trans ((mul_le_mul_of_nonneg_left (Offset.all_weight hh hl)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (show _ = 32000*4*H*𝑽 by ring))

end Slice
end Moat
