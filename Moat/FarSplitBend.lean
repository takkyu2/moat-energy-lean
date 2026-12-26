module

public import Moat.FarSplitSupport

/-! # Vanishing second-difference ratio for the ordered quartet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
local notation "𝑸" => pole L e
local notation "𝑷" => prob e C H h D
local notation "𝒓" => 𝑺+pole L e
local notation "𝑨" => main e C H h D U
local notation "𝑫" => Scatter.prob C H h D
variable (m : Scatter.Range L r K (a/2) C ε H h D)
omit [NeZero L] in
theorem high_sq (hp : height p ≤ b) : bend p ≤ b^2*kin p := by
  have he := pow_le_pow_left₀ (height_nonneg _) hp 2
  rw [height,sq_abs] at he
  rw [bend,show 4 = 2+2 by decide,pow_add,kin]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

include m
theorem height_bound (ht : placed 𝑺 a H ρ U) (he : 𝑨 k l p q ≠ 0) :
    legs bend k l p q ≤ (17*C*D)^2 * legs kin k l p q := by
  obtain ⟨hl,hu,hp⟩ := live he
  obtain ⟨hn,hq,hv⟩ := ht p q hu
  obtain ⟨_,hd,hg,_⟩ := separate m hv hp
  have hh : H ≤ C*D := by
    have hd' := le_mul_of_one_le_left m.Dpos.le m.slope
    linarith only [margin m,m.span,m.hpos,hd']
  have hg' := hg.trans (mul_le_mul_of_nonneg_left hd
    (by linarith only [m.slope] : 0 ≤ 8*C))
  have hk := ArcFill.tip (height_pole m.box e) hg'
  have hl' : height l ≤ height (𝑺-p-q) + 2*gap (k-𝑸) 0 := by
    rw [show l = (𝑺-p-q)-(k-𝑸) by rw [hl];abel]
    exact (change_g _ (𝑺-p-q)).trans (add_le_add le_rfl (Cloud.gap_back ..))
  rw [legs,legs,mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add (high_sq ?_) (high_sq ?_))
    (high_sq ?_)) (high_sq ?_) <;> linarith only [hh,hk,hg',hl',hv.2,hn.2.1,hq.2,m.thick]

theorem bend_bound (ht : placed 𝑺 a H ρ U) :
    debt 𝒓 bend 𝑨 ≤ (17*C*D)^2 * debt 𝒓 kin 𝑨 := by
  have hv := volume_pos L
  rw [debt,debt,mul_left_comm ((17*C*D)^2),←scan_mul 𝒓 ((17*C*D)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q _
  by_cases he : 𝑨 k l p q = 0
  · simp [he]
  exact (mul_le_mul_of_nonneg_right (height_bound m ht he) (sq_nonneg _)).trans_eq (by ring)

end FarSplit
end Moat
