module

public import Moat.TrayPath
public import Moat.Cloud

/-! # Control of every momentum visited by a mixed difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {ρ : Index L → Site L} {p q : Site L}

theorem short_move (hv : Short p) (q : Site L) : gap q (q-p) ≤ 4*step L := by
  have ht := step_pos L
  have ha : |angle (1:ZMod L)| ≤ step L := by
    rw [abs_of_nonneg (angle_bounds _).1,angle,←mul_div_assoc,step]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_of_le_one_right (by positivity)
    exact_mod_cast (by simpa only [Nat.cast_one] using (show ((1:ℕ):ZMod L).val ≤ 1 by
      rw [ZMod.val_natCast];exact Nat.mod_le ..))
  have he (v : Site L) (hv : Ax v) : Tiny (step L) v := by
    have hz : |angle (0:ZMod L)| ≤ step L := by simpa [angle] using ht.le
    rcases hv with rfl|rfl
    · exact ⟨ha,hz⟩
    exact ⟨hz,ha⟩
  rcases hv with rfl|hv|hv
  · rw [sub_zero,gap_zero];positivity
  · simpa only [sub_add_cancel] using gap_tiny (q-p) (he _ hv)
  rw [gap_comm,sub_eq_add_neg]
  exact gap_tiny _ (he _ hv)

theorem spread (hp : Path ρ) (hy : Reach n x y) :
    gap (ρ x) (ρ y) ≤ 4*n*step L := by
  induction n generalizing x with
  | zero => rw [show y = x from hy,gap_zero];simp
  | succ n ih =>
    push_cast
    rcases hy with hy|⟨u,hu,hy⟩
    · linarith only [ih hy,step_pos L]
    have hg : gap (ρ x) (ρ (x-u)) ≤ 4*step L := by rw [hp.1];exact short_move (hp.2 u hu) _
    linarith only [ih hy,hg,gap_tri (ρ x) (ρ (x-u)) (ρ y)]

theorem shell_move (hp : Path ρ) (hy : Reach n x y) :
    height (ρ x) ≤ height (ρ y)+4*n*step L ∧
      height (ρ y) ≤ height (ρ x)+4*n*step L := by
  have hh := spread hp hy
  exact ⟨(change_g ..).trans (add_le_add le_rfl hh),(change_g ..).trans
    (add_le_add le_rfl ((gap_comm ..).trans_le hh))⟩

end Tray
end Moat
