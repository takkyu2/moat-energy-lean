module

public import Moat.TipSplitLaw

/-! # Occupation and all five extra contact rows of the endpoint correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TipSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable {i j : ZMod L}
local notation "𝑸" => FarSplit.pole L e
local notation "𝒓" => 𝑺+FarSplit.pole L e
theorem size (hr : 0 < r) (hu : r ≤ 1) (e : Bool) (U : Duet.Kernel L) :
    Slice.total (𝑺+FarSplit.pole L e) (main e r U) ≤ 16/r^3 * Duet.second U := by
  have hv := volume_pos L
  have he : Slice.total (𝑺+FarSplit.pole L e) (main e r U) =
      𝑽/4 * (∑ k, law (FarSplit.pole L e) r k^2) * Duet.second (last U) := by
    rw [Slice.total_eq,←scan_ab]
    simp only [scan,ab,sqr,main,mul_pow,div_pow,Duet.second,←sum_mul,←mul_sum,←sum_div]
    ring
  rw [he,second_last]
  refine mul_le_mul_of_nonneg_right ?_ (Slice.second_pos U)
  refine (mul_le_mul_of_nonneg_left (law_sq hr hu (FarSplit.pole L e)) (by positivity : 0 ≤ 𝑽/4)).trans_eq ?_
  field_simp
  norm_num

theorem trace (hi : 0 < H) (hl : 1 ≤ H*L) (hr : 0 < r) (hu : r ≤ 1)
    (ht : placed 𝑺 a H ρ U) (hs : Slice.swap (last U) = last U) (e : Bool) :
    Duet.second (row (𝑺+FarSplit.pole L e) (main e r U)-last U) ≤ 655360000*H/r^3 * Duet.second U := by
  have hh : Slice.half (last U) + Slice.swap (Slice.half (last U)) = last U := by
    funext p q
    have hx : last U q p = last U p q := congrFun (congrFun hs p) q
    simp only [Pi.add_apply,Slice.swap,Slice.half,hx];ring
  have hm (k l p q : Site L) (_ : k+l+p+q = (𝑺+FarSplit.pole L e)) (he : main e r U k l p q ≠ 0) :
      p ∈ shell L H ∧ q ∈ shell L H := by
    obtain ⟨hp,hq,_⟩ := last_support ht (main_live he).2
    exact ⟨mem_shell.mpr hp.2,mem_shell.mpr hq.2⟩
  rw [Slice.row_eq,main_face hr hu,hh,add_sub_cancel_left]
  have hx := (Slice.two_legs hm (Slice.strip_area hi hl)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (size hr hu e U)
      (by positivity)) (by norm_num))
  exact (Slice.pair_bound _).trans ((mul_le_mul_of_nonneg_left hx
    (by norm_num)).trans_eq (by ring))

end TipSplit
end Moat
