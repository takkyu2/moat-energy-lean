module

public import Moat.SpanCover
public import Moat.ShearArc

/-! # A transverse pair with unequal radial cutoffs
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


/-- The first leg can have a narrower shell, even far beyond tangency. -/
def strip (P : Site L) (t u : ℝ) :=
  univ.filter fun q => height q ≤ t ∧ height (P-q) ≤ u

theorem windows (hr : 0 < r) (ht : 0 < t) (hu : t ≤ u)
    (hk : height k ≤ u) (hl : height l ≤ u) (hk' : height k ≤ r^2)
    (hl' : height l ≤ r^2) (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r) :
    strip (k+l) t u ⊆ ({k,l,-k} : Finset (Site L)).biUnion
      (fun v => Aperture.window v (10^46*(u/r)) t) := by
  intro q hq
  have hp := ht.trans_le hu
  obtain ⟨_,hq,hq'⟩ := mem_filter.mp hq
  have hh : SpanPair.Close r (100*u) k l :=
    ⟨hk.trans (by linarith),hl.trans (by linarith),hk',hl',by rwa [hb],hb.ge,hb.le.trans (by linarith)⟩
  have hz : SpanPair.dist r (k+l) (k+l-q+q) = 0 := by
    rw [sub_add_cancel,SpanPair.dist_zero]
  obtain ⟨v,hv,h⟩ := SpanPair.inside (k':=k+l-q) (l':=q) hh hr hp hq' (hq.trans hu)
    (hz.le.trans (by positivity)) (hz.le.trans (by positivity))
  exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_shell.mpr hq,h⟩⟩

theorem strip_count (hr : 0 < r) (ht : 0 < t) (hu : t ≤ u) (hm : 1 ≤ t*L)
    (hk : height k ≤ u) (hl : height l ≤ u) (hk' : height k ≤ r^2)
    (hl' : height l ≤ r^2) (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r) :
    ((strip (k+l) t u).card:ℝ) ≤ 10^50*𝑉/r*u*t := by
  have hv := volume_pos L
  have hp := ht.trans_le hu
  have hh : t ≤ 10^46*(u/r) := by
    have hi := hb.ge.trans (s_range _)
    have hd : u ≤ u/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hp.le hi)
    linarith
  have hc : (({k,l,-k} : Finset (Site L)).card:ℝ) ≤ 3 := by
    have h₁ := card_insert_le k ({l,-k} : Finset (Site L))
    have h₂ := card_insert_le l ({-k} : Finset (Site L))
    rw [card_singleton] at h₂
    exact_mod_cast (show ({k,l,-k} : Finset (Site L)).card ≤ 3 by omega)
  refine (Nat.cast_le.mpr ((card_le_card (windows hr ht hu hk hl hk' hl' ha hb)).trans
    card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun v _ => Track.window_size ht hm hh v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  field_simp
  linarith only [show 0 ≤ 𝑉*u*t by positivity]

theorem count (hr : 0 < r) (ht : 0 < t) (hm : 1 ≤ t*L)
    (hk : height k ≤ t) (hl : height l ≤ t) (hk' : height k ≤ r^2)
    (hl' : height l ≤ r^2) (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r) :
    ((Trio.joint (k+l) t).card:ℝ) ≤ 10^50*𝑉/r*t^2 := by
  rw [sq,←mul_assoc]
  exact strip_count hr ht le_rfl hm hk hl hk' hl' ha hb

end PairLog
end Moat
