module

public import Moat.PairLogCore

/-! # Lattice counts at the scale of the inverse kinetic denominator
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


theorem disk_eq (ht : δ ≤ t) (P : Site L) :
    disk (depth δ P) t = Trio.joint P t := by
  ext q
  simp [disk,depth,Trio.joint,max_le_iff,ht]

theorem disk_full (ht : δ ≤ 3) (P : Site L) : disk (depth δ P) 3 = univ := by
  have hh (q : Site L) : height q ≤ 3 :=
    mem_shell.mp (by rw [shell_full L le_rfl];exact mem_univ q)
  rw [disk_eq ht]
  exact filter_true_of_mem (fun q _ => ⟨hh q,hh (P-q)⟩)

theorem disk_count (hr : 0 < r) (hd : 0 < δ) (hm : 1 ≤ δ*L) (hd' : δ ≤ r^2)
    (hk : height k ≤ δ) (hl : height l ≤ δ)
    (ha : |s k.2| ≤ r/4) (hb : |s l.2| = r) (t : ℝ) (ht : δ ≤ t) :
    ((disk (depth δ (k+l)) t).card:ℝ) ≤ 10^50*𝑉/r*t^2 := by
  rw [disk_eq ht]
  exact count hr (hd.trans_le ht) (hm.trans (by gcongr)) (hk.trans ht) (hl.trans ht)
    (hk.trans hd') (hl.trans hd') ha hb

theorem outer (hd : 0 < δ) (ht : δ ≤ t) (ht' : t ≤ 3) (hD : 0 ≤ D)
    (hc : ∀ a, t ≤ a → ((disk (depth δ P) a).card:ℝ) ≤ D*a^2) :
    ∑ q ∈ univ \ disk (depth δ P) t, Trio.inverse δ P q ≤ 8*D*(1+log (3/t)) := by
  have hp := hd.trans_le ht
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3/t) (by norm_num : (1:ℝ)<2)
  have hh := outside_steps (h:=depth δ P) (f:=fun _ => 1) (fun _ => zero_le_one) hp hD
    (fun a ha => by simpa using hc a ha) ht' ((div_lt_iff₀ hp).mp hj).le
  rw [disk_full (ht.trans ht')] at hh
  refine (sum_le_sum fun q _ => inv_bound hd P q).trans ?_
  convert hh using 3
  congr 1
  exact Subsingleton.elim ..

end PairLog
end Moat
