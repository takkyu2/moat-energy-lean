module

public import Moat.FarSplitSum
public import Moat.FarSplitOpening

/-! # Charging both unscattered legs to a vanishing relative excess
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
theorem low_cost (hp : height p ≤ H) : kin p ≤ H^2 := by
  have he := pow_le_pow_left₀ (height_nonneg _) hp 2
  rw [height,sq_abs] at he
  exact he

include m
theorem charge (ht : placed 𝑺 a H ρ U) (he : 𝑨 k l p q ≠ 0) :
    legs kin k l p q ≤ (1+8*ε^2)*energy 𝑸 (𝑺-p-q) k := by
  obtain ⟨hl,hu,hp⟩ := live he
  obtain ⟨hn,hq,_⟩ := ht p q hu
  have hi := head_kin m hp
  have ha : h ≤ step e k := Scatter.Range.horiz_bound hp
  have hb := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ m.hpos.le ha 2).trans hi) (sq_nonneg ε)
  have hd := pow_le_pow_left₀ m.thick.le m.low 2
  rw [mul_pow] at hd
  have hh : kin p + kin q ≤ 8*ε^2*kin k := by
    linarith only [hd,hb,low_cost hn.2.1,low_cost hq.2]
  rw [legs,energy,←hl]
  linarith only [hh,kin_pos (𝑺-p-q),mul_nonneg (sq_nonneg ε) (kin_pos (𝑺-p-q)),
    mul_nonneg (sq_nonneg ε) (kin_pos l)]

theorem excess (ht : placed 𝑺 a H ρ U) :
    debt 𝒓 kin 𝑨 ≤ (1+8*ε^2)*amount 𝑸 𝑨 := by
  have hv := volume_pos L
  rw [debt,amount,mul_left_comm (1+8*ε^2),←scan_mul 𝒓 (1+8*ε^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q _
  by_cases he : 𝑨 k l p q = 0
  · simp [he]
  exact (mul_le_mul_of_nonneg_right (charge m ht he) (sq_nonneg _)).trans_eq (by ring)

theorem price (ht : placed 𝑺 a H ρ U)
    (hc : r*π ≤ ∫ t in Atlas.cut K, Atlas.profile t)
    (hs : r*Y ≤ 2*log (D/(4*h))) (hy : 4*π ≤ r^4*Y) :
    face 𝒓 𝑨 = U ∧ debt 𝒓 kin 𝑨 ≤ (1+8*ε^2)*(FarSplit.budget U/(r^4*Y)) :=
  ⟨face_main (fun p q hu => (bound m hc hs hy (ht p q hu).2.2 e).1),
   (excess m ht).trans (mul_le_mul_of_nonneg_left (amount_le m ht hc hs hy) (by positivity))⟩

end FarSplit
end Moat
