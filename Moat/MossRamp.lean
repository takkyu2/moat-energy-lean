module

public import Moat.Moss

/-! # Separated transition bands for a logarithmic cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

def scale (j : ℕ) := 32*(8:ℝ)^j

theorem lower (j : ℕ) : 32 ≤ scale j := by
  unfold scale
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤8) (n:=j)]

theorem pos (j : ℕ) : 0 < scale j := by linarith only [lower j]

theorem separated (h : i < j) : 8*scale i ≤ scale j := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) (show i+1 ≤ j from h)
  rw [pow_succ] at he
  unfold scale
  linarith only [he]

def ramp (j : ℕ) (d : ℝ) : ℝ := max (1 - max ((d-scale j)/scale j) 0) 0

theorem unit (j : ℕ) (d : ℝ) : 0 ≤ ramp j d ∧ ramp j d ≤ 1 :=
  ⟨le_max_right ..,max_le (sub_le_self _ (le_max_right ..)) zero_le_one⟩

theorem flat (hd : d ≤ scale j) : ramp j d = 1 := by
  rw [ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (pos j).le),
    sub_zero,max_eq_left zero_le_one]

theorem empty (hd : 2*scale j ≤ d) : ramp j d = 0 := by
  have he : 1 ≤ (d-scale j)/scale j := (le_div_iff₀ (pos j)).mpr (by linarith)
  exact max_eq_right (sub_nonpos.mpr (he.trans (le_max_left ..)))

theorem change (h : adjacent x y) (p : Site B) (j : ℕ) :
    |ramp j (reach y p)-ramp j (reach x p)| ≤ 16/scale j := by
  unfold ramp
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (pos j)]
  exact div_le_div_of_nonneg_right (change_le h _) (pos j).le

end Moss
end Moat
