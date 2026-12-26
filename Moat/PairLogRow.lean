module

public import Moat.PairLogRates

/-! # The transverse three-leg row on the two axes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

def price (r σ w : ℝ) (v : Site L) :=
  log (1/w)/(π*r) + 10^70/r*(tax w v*loss r w (radius σ v))

theorem estimate (hσ : 0 < σ) (hw : 0 < w) (hw' : w ≤ 1)
    (hT : 10^16*radius σ v ≤ r^2) (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hk : height k ≤ e*σ) (hl : height l ≤ e*σ)
    (hu : 10^8*|s k.2| ≤ e*r) (hv : 10^8*|Chords.c k.1| ≤ e*r)
    (hr : 0 < r) (hb : |s l.2| = r) :
    row σ w (k+l) v ≤ price r σ w v := by
  have hh := radius_pos hσ v
  have ht : σ ≤ radius σ v := le_max_left ..
  have h₁ := mul_le_mul_of_nonneg_left ht he
  have h₂ := h₁.trans (mul_le_of_le_one_left hh.le he')
  have h₃ := hm.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L))
  have h₄ : |s k.2| ≤ r/4 := by
    linarith only [hu,mul_le_of_le_one_left hr.le he',hr]
  have hd : radius σ v ≤ r^2 := by linarith only [hT,hh]
  have h₅ := exchange_le hr hh h₃ hd (hk.trans h₂) (hl.trans h₂) h₄ hb hw hL
  have h₆ := exchange_le hr hh h₃ hd (hk.trans h₂) (hl.trans h₂) h₄ hb hh h₃
  rw [max_self,div_self hh.ne',log_one,mul_zero,add_zero] at h₆
  have h₇ := sharp hh hT he he' (hs.trans h₁) h₃ (hk.trans h₁) (hl.trans h₁) hu hv hr hb
  refine (row_le hσ w (k+l) v).trans ?_
  refine le_trans ?_ (fees hr (hb.ge.trans (s_range _)) hw hw' hh he he' he₀ (tax_one hw v))
  exact add_le_add (add_le_add h₇ (mul_le_mul_of_nonneg_left h₆ (by norm_num)))
    (mul_le_mul_of_nonneg_left h₅ (mul_nonneg (by norm_num) (tax_nonneg ..)))

omit [NeZero L] in
theorem tax_turn (o : Bool) (w : ℝ) (v : Site L) : tax w (turn o v) = tax w v := by
  rw [tax,tax,turn_height]

theorem rotate (o : Bool) (σ w : ℝ) (P v : Site L) :
    row σ w (turn o P) v = row σ w P v := by
  cases o
  · rfl
  rw [row,row]
  congr 1
  symm
  apply Fintype.sum_equiv (Side.turn L)
  intro q
  change meter σ w q (P-q) v = meter σ w (turn true q) (turn true (P-q)) v
  simp only [meter,Track.weight,propagator,sumSq,turn_height]

end PairLog
end Moat
