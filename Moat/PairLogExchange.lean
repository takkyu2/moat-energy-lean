module

public import Moat.PairLogTail
public import Moat.PairLogBound

/-! # The exchange integral, with the third radial scale retained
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


variable {X : Type*} [Fintype X] {h f : X → ℝ} {j : ℕ}

theorem two_rates (hf : ∀ q, 0 ≤ f q) (hd : 0 < δ) (hD : 0 ≤ D)
    (hh : ∀ q, δ ≤ h q) (hc : ∀ a, δ ≤ a → ∑ q ∈ disk h a, f q ≤ D*a^2)
    (hw : 0 < w) (hc' : ∀ a, δ ≤ a → ∑ q ∈ disk h a, f q ≤ D*w*a)
    (hu : disk h u = univ) :
    ∑ q, f q / (h q)^2 ≤ D*(13+8*log (max w δ/δ)) := by
  have hp : 0 < max w δ := hw.trans_le (le_max_left ..)
  have ht : δ ≤ max w δ := le_max_right ..
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (u/(max w δ)) (by norm_num : (1:ℝ)<2)
  have ha := decay_steps hf hp (mul_nonneg hD hw.le) (fun a he => hc' a (ht.trans he))
    ((div_lt_iff₀ hp).mp hi).le
  rw [hu] at ha
  have hb : 4*(D*w)/(max w δ) ≤ 4*D := by
    rw [div_le_iff₀ hp,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
  rw [←sum_sdiff (subset_univ (disk h (max w δ)))]
  refine (add_le_add (ha.trans hb) (initial hf hd hD hh hc ht)).trans_eq ?_
  ring

def exchange (δ w : ℝ) (P : Site L) :=
  (∑ q, Track.weight w q * Trio.inverse δ P q) / 𝑉

theorem exchange_le (hr : 0 < r) (hd : 0 < δ) (hm : 1 ≤ δ*L) (hd' : δ ≤ r^2)
    (hk : height k ≤ δ) (hl : height l ≤ δ) (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r)
    (hw : 0 < w) (hL : 1 ≤ w*L) :
    exchange δ w (k+l) ≤ 10^51/r*(13+8*log (max w δ/δ)) := by
  have hv := volume_pos L
  have hi := hd'.trans (pow_le_one₀ hr.le (hb.ge.trans (s_range _)))
  have hc (a : ℝ) (haa : δ ≤ a) :
      ∑ q ∈ disk (depth δ (k+l)) a, Track.weight w q ≤ 10^51*𝑉/r*a^2 := by
    refine (sum_le_sum fun q _ => Track.weight_le hw q).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine (disk_count hr hd hm hd' hk hl ha hb a haa).trans ?_
    gcongr <;> norm_num
  have hh := two_rates (Track.weight_pos w) hd (by positivity) (le_depth δ (k+l))
    hc hw (weighted_count hr hd hm hd' hk hl ha hb hw hL)
    (disk_full (hi.trans (by norm_num)) _)
  rw [exchange]
  refine (div_le_div_of_nonneg_right ((sum_le_sum fun q _ => ?_).trans hh) hv.le).trans_eq ?_
  · rw [←mul_one_div (Track.weight w q)]
    exact mul_le_mul_of_nonneg_left (inv_bound hd _ q) (Track.weight_pos w q)
  field_simp

end PairLog
end Moat
