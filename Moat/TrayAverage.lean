module

public import Moat.TrayEdge
public import Moat.LensCharges

/-! # Iteration of packet averaging and contraction of stencil bounds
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

variable {w : ℝ} {m : ℕ} {Z : Finset (Site L)} {v k : Site L}
    {W : Site L → I → ℝ} {ρ : Index L → Site L}

theorem small_edge (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    (h : ∀ k, Ball B (W k)) (hv : Short v) (k : Site L) :
    Ball B (rise d v (Trio.smooth (Cloud.part L w) W) k) := by
  rw [box_eq]
  have he := fun v (hv : Ax (L:=L) v) =>
    positive_edge (side_le hw hw') (side_pos L w) hd (side_large hw hh) h hv
  rcases hv with rfl|hv|hv
  · have hb : 0 ≤ B := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (h k)
    simpa only [Ball,rise,sub_zero,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero] using hb
  · exact he v hv k
  simpa only [Ball,rise,sub_neg_eq_add,sub_add_cancel,mul_pow,sub_sq_comm
    (Trio.smooth _ W (k-v) _)] using he (-v) hv (k-v)

def run (Z : Finset (Site L)) (W : Site L → I → ℝ) : ℕ → Site L → I → ℝ
  | 0 => W
  | n+1 => Trio.smooth Z (run Z W n)

theorem roll (Z : Finset (Site L)) (W : Site L → I → ℝ) (n : ℕ) :
    run Z W (n+1) = run Z (Trio.smooth Z W) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (Trio.smooth Z) ih

theorem rise_run (Z : Finset (Site L)) (W : Site L → I → ℝ) (d : ℝ) (v : Site L) (n : ℕ) :
    rise d v (run Z W n) = run Z (rise d v W) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,←ih]
    funext k i
    simp only [rise,Trio.smooth,Lens.blur,Trio.row,sub_add_eq_add_sub,←sum_sub_distrib,
      ←sub_div,←mul_sum,mul_div_assoc]

theorem keep (h : ∀ k, Ball B (W k)) (hz : 0 < (Z.card:ℝ)) (k : Site L) :
    Ball B (Trio.smooth Z W k) := by
  simp only [Ball,Trio.smooth,Lens.blur,Trio.row,div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ => Lens.linear_CS Z (fun z => W (k+z) i)).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=Z) fun z _ => h (k+z)) hz.le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem part_pos (hw : 0 < w) (hw' : w ≤ 1) : 0 < ((Cloud.part L w).card:ℝ) := by
  rw [box_eq,card_product,square_card (side_le hw hw'),Nat.cast_mul]
  exact mul_pos (side_pos ..) (side_pos ..)

end Tray
end Moat
