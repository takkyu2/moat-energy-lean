module

public import Moat.LimeRows

/-! # An integrable exchange price without the principal logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Shear
variable {o : Bool} {J g h m : Site L → Site L → ℝ}

theorem domination (σ w : ℝ) (P v : Site L) : direct σ P v ≤ PairLog.row σ w P v := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (volume_pos L).le
  exact le_mul_of_one_le_left (prop_pos ..) (le_add_of_nonneg_right (mul_nonneg
    (tax_nonneg ..) (add_nonneg (Track.weight_pos ..) (Track.weight_pos ..))))

theorem left_le (hσ : 0 < σ) (w : ℝ) (P v : Site L) :
    left σ w P v ≤ 2*tax w v*PairLog.exchange (PairLog.radius σ v) w P := by
  rw [left,PairLog.exchange,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (volume_pos L).le
  refine (mul_le_mul_of_nonneg_left (prop_le hσ ..)
    (mul_nonneg (tax_nonneg ..) (Track.weight_pos ..))).trans_eq ?_
  ring

theorem turn (o : Bool) (δ w : ℝ) (P : Site L) :
    PairLog.exchange δ w (Shear.turn o P) = PairLog.exchange δ w P := by
  cases o
  · rfl
  rw [PairLog.exchange,PairLog.exchange]
  congr 1
  symm
  apply Fintype.sum_equiv (Side.turn L)
  intro k
  change Track.weight w k * Trio.inverse δ P k =
    Track.weight w (Shear.turn true k)*Trio.inverse δ (Shear.turn true P) (Shear.turn true k)
  rw [Trio.inverse,Trio.inverse,Track.weight,Track.weight,turn_height,
    show Shear.turn true P - Shear.turn true k = Shear.turn true (P-k) from rfl,turn_height]

theorem absorb (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < δ) (ht : 0 ≤ t) (w : ℝ) :
    2*t*(10^51/r*(13+8*log (max w δ/δ))) ≤
    10^70/r*(t*PairLog.loss r w δ) := by
  have hx := log_nonneg ((one_le_div hr).mpr hr')
  have hy := log_nonneg ((one_le_div hd).mpr (le_max_right w _))
  unfold PairLog.loss
  apply le_of_mul_le_mul_left _ hr
  field_simp
  linarith only [ht,mul_nonneg ht hx,mul_nonneg ht hy]

theorem arc (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w)
    (he : 0 ≤ e) (he' : e ≤ 1) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (hT : 10^16*PairLog.radius σ v ≤ α^2)
    (ha : Arc α (e*α/10^9) σ o P k l) :
    left σ w P v ≤ toll σ w (jac o l) v := by
  obtain ⟨hk,hl,hg,hk',_,hj⟩ := ha
  have hr := hα.trans_le hj
  have hu : jac o l ≤ 1 := s_range _
  have h₁ := mul_le_mul_of_nonneg_left hj he
  have h₂ := mul_le_of_le_one_right he hu
  have h₃ := mul_le_of_le_one_right (mul_nonneg he hα.le) hσ'
  have h₄ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hσ.le
  have hv : gap (P-l) k ≤ 2*gap P (k+l) := by
    simpa only [←sub_eq_add_neg,add_sub_cancel_right] using gap_shift P (k+l) (-l)
  have hd := radius_pos hσ v
  have hb : σ ≤ PairLog.radius σ v := le_max_left ..
  have hc := hm.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L))
  have hδ : PairLog.radius σ v ≤ jac o l ^2 := by
    linarith only [hd,hT,pow_le_pow_left₀ hα.le hj 2]
  refine (left_le hσ w P v).trans ?_
  rw [←Lime.turn o,show Shear.turn o P = Shear.turn o (P-l) + Shear.turn o l by
    rw [←turn_add,sub_add_cancel]]
  refine (mul_le_mul_of_nonneg_left (exchange_le hr hd hc hδ ?_ ?_ ?_ rfl hw hL)
    (mul_nonneg (by norm_num) (tax_nonneg ..))).trans (absorb hr hu hd (tax_nonneg ..) _)
  · rw [turn_height]
    linarith only [change_g (P-l) k,hv,hg,hk,h₄,mul_nonneg he hσ.le,hb,mul_le_of_le_one_left hσ.le he']
  · rw [turn_height]
    linarith only [hl,h₄,mul_nonneg he hσ.le,hb,mul_le_of_le_one_left hσ.le he']
  change jac o (P-l) ≤ _
  linarith only [(perturb o k (P-l)).1,hv,hg,hk',h₁,h₃,mul_nonneg he hα.le,
    mul_le_of_le_one_left hr.le he',hr]

end Lime
end Moat
