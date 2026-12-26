module

public import Moat.PairLogDisk

/-! # Sharp logarithm with an integrable angular error on the finite square torus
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


theorem pair (hδ : 0 < δ) (hT : δ ≤ T) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hm : 1 ≤ δ*L) (hB : B^2*T ≤ 1)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hr : 0 < |s l.2|) (hr' : 10^8*T ≤ |s l.2|^2)
    (hb : 10^8 ≤ B * |s l.2|) (ha : |s k.2| ≤ |s l.2|/4) :
    Trio.pairSum δ (k+l) ≤
      factor e * log (11/δ) / (π * |s l.2|) + 10^50/|s l.2| * (512+8*log (3/T)) := by
  have hv₀ := volume_pos L
  have ht := hδ.trans_le hT
  have hh := mul_le_of_le_one_left hδ.le he'
  have hd : δ ≤ |s l.2|^2 := by linarith
  have hd' := hd.trans (pow_le_one₀ hr.le (s_range _))
  have ht' : T ≤ 3 := by linarith only [hr',pow_le_one₀ (n:=2) hr.le (s_range _)]
  have hc := disk_count hr hδ hm hd (hk.trans hh) (hl.trans hh) ha rfl
  have hp : 0 ≤ 10^50*𝑉/|s l.2| := by positivity
  have hi := core hδ hT he he' hs hB hk hl hu hv hr hr' hb ha hd' hp hc
  have ho := outer hδ hT ht' hp (fun a h => hc a (hT.trans h))
  rw [Trio.pairSum,←sum_sdiff (subset_univ (disk (depth δ (k+l)) T)),add_div]
  refine (add_le_add (div_le_div_of_nonneg_right ho hv₀.le) hi).trans_eq ?_
  field_simp
  ring

theorem sharp (hδ : 0 < δ) (hT : 10^16*δ ≤ r^2) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hm : 1 ≤ δ*L)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : 10^8*|s k.2| ≤ e*r) (hv : 10^8*|Chords.c k.1| ≤ e*r)
    (hr : 0 < r) (hb : |s l.2| = r) :
    Trio.pairSum δ (k+l) ≤
      factor e * log (11/δ) / (π*r) + 10^50/r*(512+8*log (3*10^16/r^2)) := by
  subst r
  have hr' := mul_le_of_le_one_left hr.le he'
  have ht : δ ≤ |s l.2|^2/10^16 := by linarith only [hT]
  have hh : (10^8/|s l.2|)^2*(|s l.2|^2/10^16) ≤ 1 := by field_simp;norm_num
  refine (pair hδ ht he he' hs hm hh hk hl ?_ ?_ hr ?_ ?_ ?_).trans_eq ?_
  · rw [←mul_div_assoc,div_le_iff₀ hr,mul_comm];exact hu
  · rw [←mul_div_assoc,div_le_iff₀ hr,mul_comm];exact hv
  · linarith only [sq_nonneg |s l.2|]
  · rw [div_mul_cancel₀ _ hr.ne']
  · linarith only [hr,hu,hr']
  rw [div_div_eq_mul_div]

end PairLog
end Moat
