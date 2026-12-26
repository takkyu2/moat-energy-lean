module

public import Moat.FluxParseval

/-! # A pointwise price with integrable angular and radial logarithms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

open Moat.PairLog

def tariff (a σ w : ℝ) (j : ℝ) (v : Site L) :=
  log (1/w)+π*10^70*(tax w v*loss j w (PairLog.radius σ v))+3*π*a

omit [NeZero L] in
theorem loss_pos (hw : 0 < w) (hσ : 0 < σ) (ht : 0 < t) (ht' : t ≤ 1)
    (v : Site L) : 0 ≤ loss t w (PairLog.radius σ v) := by
  have h₁ := log_nonneg ((one_le_div ht).mpr ht')
  have h₂ := log_nonneg ((one_le_div (radius_pos hσ v)).mpr (le_max_right w _))
  unfold loss
  positivity

omit [NeZero L] in
theorem tariff_pos (ha : 0 ≤ a) (hw : 0 < w) (hw' : w ≤ 1) (hσ : 0 < σ)
    (ht : 0 < t) (ht' : t ≤ 1) (v : Site L) :
    0 ≤ tariff a σ w t v := by
  have h₁ := log_nonneg ((one_le_div hw).mpr hw')
  have h₂ := loss_pos hw hσ ht ht' v
  have h₃ := tax_nonneg w v
  unfold tariff
  positivity

omit [NeZero L] in
theorem buy (ha : 0 ≤ a) (ht : 0 < t) (htr : t ≤ r) (hr' : r ≤ 1)
    (σ w : ℝ) (v : Site L) :
    π*r*(price r σ w v+3*a) ≤ tariff a σ w t v := by
  have hr := ht.trans_le htr
  have h₁ : loss r w (PairLog.radius σ v) ≤ loss t w (PairLog.radius σ v) :=
    add_le_add (add_le_add le_rfl (log_le_log (by positivity)
      (one_div_le_one_div_of_le ht htr))) le_rfl
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ π*10^70*tax w v from mul_nonneg (by positivity) (tax_nonneg ..))
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ 3*π*a) hr'
  rw [price,tariff,mul_add,mul_add,mul_div_cancel₀ _ (by positivity : π*r ≠ 0),
    show π*r*(10^70/r*(tax w v*loss r w (PairLog.radius σ v))) =
      π*10^70*(tax w v*loss r w (PairLog.radius σ v)) by field_simp]
  linarith only [h₂,h₃]

omit [NeZero L] in
theorem price_pos (ha : 0 ≤ a) (hw : 0 < w) (hw' : w ≤ 1) (hσ : 0 < σ)
    (hr : 0 < r) (hr' : r ≤ 1) (v : Site L) : 0 ≤ price r σ w v+3*a := by
  have h₁ := log_nonneg ((one_le_div hw).mpr hw')
  have h₂ := loss_pos hw hσ hr hr' v
  have h₃ := tax_nonneg w v
  unfold price
  positivity

end Flux
end Moat
