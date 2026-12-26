module

public import Moat.OrchardBlock
public import Moat.CompassSight
public import Moat.AxialArea
public import Moat.PairLogRates

/-! # Joint sublevel count for the smallest transverse angle and the scaled height
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Orchard

open Moat.Chords Moat.Shear Moat.Spectral Moat.Compass Moat.PairLog
variable {L : ℕ} [NeZero L] {k q : Site L}
    {α B w T t p r b σ η ρ δ : ℝ} {o : Bool}
local notation "𝑉" => volume L

def distance (σ w : ℝ) (k : Site L) := PairLog.radius σ k/w

theorem axis (hp : 0 < p) (hk : transverseMin α k ≤ p)
    (ht : 0 < t) (ht' : t ≤ (2*p)^2) (ht₀ : t ≤ 1/4) (hh : height k ≤ t) :
    k ∈ edges L (9*(2*p)^2) t := by
  have he := (max_le_iff.mp hk).2
  have hu : min (jac false k) (jac true k) ≤ 2*p := by linarith only [he]
  obtain ⟨o,ho⟩ : ∃ o, jac o k ≤ 2*p := by
    rcases min_le_iff.mp hu with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have hx : 0 < 2*p := by positivity
  refine Axial.edge_mem (o:=o) hx ht₀ ht' ?_
  rw [Axial.cap,cut,if_pos (mem_shell.mpr hh),EdgeMask.tip_core hx ho]
  exact one_ne_zero

theorem cluster {S : Finset (Site L)} (hp : 0 < p)
    (ht : 0 < t) (ht' : t ≤ (2*p)^2) (hl : 1 ≤ t*L)
    (hs : S ⊆ shell L t) (hc : ∀ k ∈ S, transverseMin α k ≤ p) :
    (S.card:ℝ) ≤ 600*p*t*𝑉 := by
  have hv := volume_pos L
  by_cases h : p ≤ 1/16
  · have h₀ : t ≤ 1/4 := by nlinarith
    have he := edges_card (by nlinarith : 9*(2*p)^2 ≤ 1) ht h₀ (by linarith) hl
    have h₁ : √(9*(2*p)^2) = 6*p := by
      rw [show 9*(2*p)^2=(6*p)^2 by ring,sqrt_sq (by positivity)]
    rw [h₁] at he
    refine le_trans (Nat.cast_le.mpr (card_le_card
      (fun k hk => axis hp (hc k hk) ht ht' h₀ (mem_shell.mp (hs hk))))) ?_
    linarith only [he,show 0 ≤ p*t*𝑉 by positivity]
  have hh := shell_card ht.le hl
  refine le_trans (Nat.cast_le.mpr (card_le_card hs)) (hh.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht.le) hv.le

theorem count (hw : 0 < w) (hσ : 0 < σ) (hs : σ ≤ T) (hl : 1 ≤ σ*L)
    (ht : T ≤ α^2) (hα : 0 < α) :
    Count (shell L T) (transverseMin α) (distance σ w) (600*w*𝑉) := by
  intro p r hp hr
  have hv := volume_pos L
  let S := block (shell L T) (transverseMin α) (distance σ w) p r
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨k,hk⟩
  · rw [he,card_empty,Nat.cast_zero];positivity
  have hu (q : Site L) (hq : q ∈ S) : σ ≤ r*w ∧ height q ≤ r*w :=
    max_le_iff.mp ((div_le_iff₀ hw).mp (mem.mp hq).2.2)
  have ha : α ≤ p := (le_max_left _ _).trans (mem.mp hk).2.1
  have hf := le_min hs (hu k hk).1
  have hb : min T (r*w) ≤ (2*p)^2 := (min_le_left ..).trans
    (ht.trans (pow_le_pow_left₀ hα.le (by linarith only [ha,hp]) 2))
  have hS : S ⊆ shell L (min T (r*w)) := fun q hq =>
    mem_shell.mpr (le_min (mem_shell.mp (mem.mp hq).1) (hu q hq).2)
  refine (cluster hp (hσ.trans_le hf) hb (hl.trans (by gcongr)) hS
    (fun _ hi => (mem.mp hi).2.1)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right T (r*w))
    (by positivity : 0 ≤ 600*p)) hv.le).trans_eq (by ring)

end Orchard
end Moat
