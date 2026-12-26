module

public import Moat.TrayFront
public import Moat.Counting

/-! # The direct difference quota costs only one radial strip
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
variable {w : ℝ} {χ f μ : Site L → ℝ} {U : I → Site L → ℝ}
    {ρ : Index L → Site L}

def directCost (n : ℕ) (B w : ℝ) := 8*w*(4^(3*n)*B)

theorem slice (hw : 0 ≤ w) (hl : 1 ≤ w*L) (hb : 0 ≤ B) (k : Site L) :
    ∑ p : Site L, ∑ _q : Site L, (if p ∈ shell L w then B/𝑉^2 else 0) ≤ 8*w*B := by
  have hv := volume_pos L
  simp only [sum_const,card_univ,nsmul_eq_mul,card_site,Nat.cast_pow,←mul_sum,
    ←sum_filter,filter_mem_eq_inter,univ_inter]
  change 𝑉*(_*_) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (shell_card hw hl)
    (show 0 ≤ B/𝑉^2 by positivity)) hv.le).trans_eq (by field_simp)

theorem direct (hw : 0 ≤ w) (hl : 1 ≤ w*L) (hb : 0 ≤ B)
    (ha : a+4*n*step L ≤ w) (ht : ∀ k, f k ≠ 0 → height k ≤ a)
    (hχ : Soft d 1 n χ) (hf : Soft d 1 n f) (hU : Coeff d B n (fun k i => U i k)) :
    Regular d (directCost n B w) n (Stem.table χ f U) := by
  rw [table_eq]
  refine regular (U:=fun x => if kp x ∈ shell L w then 4^(3*n)*B/𝑉^2 else 0)
    (fun x => ?_) (slice (B:=4^(3*n)*B) hw hl (by positivity))
  split
  · exact front hχ hf hU x
  next hx =>
    refine At.vanish (by simp [Ball]) ?_ d
    intro y hy
    have he : f (kp y) = 0 := by
      by_contra hn
      exact hx (mem_shell.mpr (((shell_move (paths L).2.1 hy).1.trans
        (add_le_add (ht _ hn) le_rfl)).trans ha))
    funext i
    simp [plain,he]

end Tray
end Moat
