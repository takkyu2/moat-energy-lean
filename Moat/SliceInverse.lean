module

public import Moat.SliceArea
public import Moat.SliceSum

/-! # Inverse-square bounds for a ball and one thin radial strip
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

theorem ball (hh : 0 < h) (hu : h ≤ 1) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (hs : ∀ k ∈ s, h ≤ f k ∧ f k ≤ 1 ∧ gap (k-Q) 0 ≤ C*f k) :
    (∑ k ∈ s, 1/f k^2) ≤ (144*C^2*(9+8*log (1/h)))*𝑽 := by
  have hv := volume_pos L
  have hC : 0 < C := zero_lt_one.trans_le hc
  rw [←sum_coe_sort s (fun k => 1/f k^2)]
  refine (quadratic (v:=fun k : s => f k.val) hh hu (C:=144*C^2*𝑽) (by positivity)
    (fun k => ⟨(hs _ k.property).1,(hs _ k.property).2.1⟩) ?_).trans_eq (by ring)
  intro t ht
  have ht' := hh.trans_le ht
  have hw : h ≤ C*t := ht.trans (le_mul_of_one_le_left ht'.le hc)
  refine le_trans ?_ ((near_area (hh.trans_le hw)
    (hl.trans (mul_le_mul_of_nonneg_right hw (by positivity))) Q).trans_eq
    (show _ = 144*C^2*𝑽*t^2 by ring))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun k : s => k.val) (fun k hk => ?_)
    (fun _ _ _ _ he => Subtype.ext he)
  exact mem_filter.mpr ⟨mem_univ _,(hs _ k.property).2.2.trans
    (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 hC.le)⟩

theorem strip (hh : 0 < h) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (ht : 0 < H) (hL : 1 ≤ H*L)
    (hs : ∀ k ∈ s, h ≤ f k ∧ f k ≤ 1 ∧ gap (k-Q) 0 ≤ C*f k ∧ height (P-k) ≤ H) :
    (∑ k ∈ s, 1/f k^2) ≤ 12800*C*H/h*𝑽 := by
  have hv := volume_pos L
  have hC : 0 < C := zero_lt_one.trans_le hc
  rw [←sum_coe_sort s (fun k => 1/f k^2)]
  refine (linear (v:=fun k : s => f k.val) hh (C:=1600*C*H*𝑽) (by positivity)
    (fun k => ⟨(hs _ k.property).1,(hs _ k.property).2.1⟩) ?_).trans_eq (by ring)
  intro t ht'
  have hu := (half_pos hh).trans_le ht'
  have hw : h ≤ 2*(C*t) := by linarith only [ht',le_mul_of_one_le_left hu.le hc]
  refine le_trans ?_ ((Track.ball_shell ht hL (hh.trans_le hw)
    (hl.trans (mul_le_mul_of_nonneg_right hw (by positivity))) (P-Q)).trans_eq
    (show _ = 1600*C*H*𝑽*t by ring))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun k : s => P-k.val) (fun k hk => ?_)
    (fun _ _ _ _ he => Subtype.ext (sub_right_inj.mp he))
  obtain ⟨_,_,hk',hm⟩ := hs _ k.property
  refine mem_filter.mpr ⟨mem_shell.mpr hm,?_⟩
  dsimp only
  rw [show P-k.val = P-Q-(k.val-Q) by abel]
  exact (Cloud.gap_back ..).trans (mul_le_mul_of_nonneg_left
    (hk'.trans (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 hC.le)) (by norm_num))

end Slice
end Moat
