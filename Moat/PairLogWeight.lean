module

public import Moat.PairLogDisk

/-! # Lattice mass when one of the legs carries a radial weight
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


theorem sum_cover {X Y : Type*} [DecidableEq X] {S : Finset X} {U : Finset Y}
    {b : Y → Finset X} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : S ⊆ U.biUnion b) (hc : ∀ y, ∑ x ∈ b y, f x ≤ A) :
    ∑ x ∈ S, f x ≤ U.card*A := by
  have hh (x : X) (hx : x ∈ S) : f x ≤ ∑ y ∈ U, if x ∈ b y then f x else 0 := by
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp (hs hx)
    rw [←sum_filter]
    exact single_le_sum (fun _ _ => hf x) (mem_filter.mpr ⟨hy,he⟩)
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  refine le_trans (b:=∑ _y ∈ U, A) ?_ (by rw [sum_const,nsmul_eq_mul])
  refine sum_le_sum fun y _ => ?_
  rw [←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun x _ _ => hf x)).trans (hc y)

theorem weighted_count (hr : 0 < r) (hd : 0 < δ) (hm : 1 ≤ δ*L) (hd' : δ ≤ r^2)
    (hk : height k ≤ δ) (hl : height l ≤ δ) (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r)
    (hw : 0 < w) (hL : 1 ≤ w*L) (t : ℝ) (ht : δ ≤ t) :
    ∑ q ∈ disk (depth δ (k+l)) t, Track.weight w q ≤ 10^51*𝑉/r*w*t := by
  have hv := volume_pos L
  have hp := hd.trans_le ht
  have hh : δ ≤ 10^46*(t/r) := by
    have hi := hb.ge.trans (s_range _)
    have he : t ≤ t/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hp.le hi)
    linarith
  have hc : (({k,l,-k} : Finset (Site L)).card:ℝ) ≤ 3 := by
    have h₁ := card_insert_le k ({l,-k} : Finset (Site L))
    have h₂ := card_insert_le l ({-k} : Finset (Site L))
    rw [card_singleton] at h₂
    exact_mod_cast (show ({k,l,-k} : Finset (Site L)).card ≤ 3 by omega)
  rw [disk_eq ht]
  have hs := windows hr hp le_rfl (hk.trans ht) (hl.trans ht)
    (hk.trans hd') (hl.trans hd') ha hb
  refine (sum_cover (A:=4000*(10^46*(t/r))*w*𝑉) (Track.weight_pos w) hs (fun v => ?_)).trans ?_
  · have he : Aperture.window v (10^46*(t/r)) t ⊆ Track.ball v (10^46*(t/r)) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    exact (sum_le_sum_of_subset_of_nonneg he (fun x _ _ => Track.weight_pos w x)).trans
      (Track.weight_sum hw (hd.trans_le hh) hL (hm.trans (by gcongr)) v)
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  field_simp
  linarith only [show 0 ≤ 𝑉*w*t by positivity]

end PairLog
end Moat
