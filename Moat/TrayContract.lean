module

public import Moat.TrayScalar

/-! # Contraction over packet indices preserving uniform square bounds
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

def Rows (B : ℝ) (M : J → H → ℝ) := ∀ j, Ball B (M j)

def dot (v : J × H → ℝ) (q : J → H → ℝ) (j : J) := ∑ h, v (j,h)*q j h

theorem dot_bound {v : J × H → ℝ} {q : J → H → ℝ}
    (hv : Ball B v) (hq : Rows C q) (hc : 0 ≤ C) : Ball (B*C) (dot v q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hc)
  rw [Fintype.sum_prod_type,sum_mul]
  exact sum_le_sum fun j _ => (sum_mul_sq_le_sq_mul_sq univ (fun h => v (j,h)) (q j)).trans
    (mul_le_mul_of_nonneg_left (hq j) (sum_nonneg fun _ _ => sq_nonneg _))

theorem At.dot {W : Index L → J × H → ℝ} {U : Index L → J → H → ℝ}
    (h : At d (Ball B) n W x) (k : At d (Rows C) n U x) (hc : 0 ≤ C) :
    At d (Ball (4^n*(B*C))) n (fun y => Tray.dot (W y) (U y)) x := by
  refine At.product ball_quad (mul_nonneg (ball_pos h) hc) h k Tray.dot
    (fun _ _ hv hw => dot_bound hv hw hc) ?_
  intro v v' w w'
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Tray.dot,
    ←sum_sub_distrib,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun h _ => by ring

theorem rows_of_ball {U : Index L → J → H → ℝ}
    (h : ∀ j, At d (Ball C) n (fun y => U y j) x) : At d (Rows C) n U x := by
  induction n generalizing U x with
  | zero => exact fun j => (h j).point
  | succ n ih =>
    exact ⟨ih (fun j => (h j).drop),fun _ hu =>
      ⟨ih (fun j => (h j).walk hu),ih (fun j => (h j).diff hu)⟩⟩

end Tray
end Moat
