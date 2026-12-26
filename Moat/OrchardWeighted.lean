module

public import Moat.OrchardCount
public import Moat.OrchardSum

/-! # Absolute lattice sum for the two transverse logarithms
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

def envelope (α σ w : ℝ) (k : Site L) :=
  potential (transverseMin α k) (distance σ w k)

theorem factor_eq (hw : 0 < w) (α σ : ℝ) (k : Site L) :
    factor (transverseMin α k) (distance σ w k) =
    PairLog.loss (transverseMin α k) w (PairLog.radius σ k) := by
  rw [factor,distance,PairLog.loss,
    show max 1 (PairLog.radius σ k/w) = max w (PairLog.radius σ k)/w by
      rcases le_total w (PairLog.radius σ k) with he|he
      · rw [max_eq_right he,max_eq_right ((one_le_div hw).mpr he)]
      rw [max_eq_left he,max_eq_left ((div_le_one hw).mpr he),div_self hw.ne'],div_div_div_cancel_right₀ hw.ne']

theorem weighted (hw : 0 < w) (hσ : 0 < σ) (hs : σ ≤ T) (hl : 1 ≤ σ*L)
    (ht : T ≤ α^2) (hα : 0 < α) (hα' : α ≤ 1) :
    ∑ k ∈ shell L T, envelope α σ w k ≤ 108000*w*𝑉 := by
  have hv := volume_pos L
  have ht₁ (k : Site L) (_ : k ∈ shell L T) : α ≤ transverseMin α k := le_max_left ..
  have ht₂ (k : Site L) (_ : k ∈ shell L T) : σ/w ≤ distance σ w k :=
    div_le_div_of_nonneg_right (le_max_left ..) hw.le
  have ht₃ (k : Site L) (hk : k ∈ shell L T) : distance σ w k ≤ T/w :=
    div_le_div_of_nonneg_right (max_le hs (mem_shell.mp hk)) hw.le
  exact (total hα (by positivity) ht₁ ht₂ (fun k _ => (transverseMin_pos hα hα' k).2)
    (by positivity) (count hw hσ hs hl ht hα) ht₃).trans_eq (by ring)

end Orchard
end Moat
