module

public import Moat.DillTotal

/-! # A probability kernel with twelve smooth differences and short support
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

def seed (X : Finset (𝑲)) (k : 𝑲) := Cloud.base X k / X.card

def kernel (L : ℕ) (w : ℝ) := level (Cloud.part L (w/100)) (seed (Cloud.part L (w/100))) 12

structure Law (w : ℝ) (μ : 𝑲 → ℝ) : Prop where
  pos : ∀ l, 0 ≤ μ l
  sum : ∑ l, μ l = 1
  size : ∀ l, μ l ≤ 11000000/(w^2*𝑽)
  short : ∀ {l}, μ l ≠ 0 → gap l 0 ≤ w/2

theorem seed_sum (hx : 0 < (X.card:ℝ)) : ∑ l, seed X l = 1 := by
  simp only [seed,Cloud.base,←sum_div,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,mul_one,div_self hx.ne']

theorem seed_size (hw : 0 < w) (hw' : w ≤ 1) (l : 𝑲) :
    seed (Cloud.part L (w/100)) l ≤ 11000000/(w^2*𝑽) := by
  have hx := part_pos (L:=L) (by positivity : 0 < w/100) (by linarith)
  have hp := volume_pos L
  rw [seed,div_le_div_iff₀ hx (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) (Cloud.base_unit _ _).2).trans ?_
  linarith only [(Cloud.part_bound (L:=L) (by positivity : 0 < w/100)
    (by linarith)).1,hx]

theorem law (hw : 0 < w) (hw' : w ≤ 1) : Law w (kernel L w) := by
  let X := Cloud.part L (w/100)
  have hx : 0 < (X.card:ℝ) := part_pos (by positivity) (by linarith)
  have ht : ∀ l ∈ X, gap l 0 ≤ w/100 := Vane.inside (by positivity) (by linarith)
  have he (l : 𝑲) : kernel L w l = ∑ v, distribution X 12 v * seed X (l+v) := integrate ..
  constructor
  · intro l
    rw [he]
    exact sum_nonneg fun v _ => mul_nonneg (nonnegative ..)
      (div_nonneg (Cloud.base_unit _ _).1 hx.le)
  · simp only [he]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl (g:=distribution X 12) fun v _ => ?_) (probability hx 12)
    rw [←mul_sum,show (∑ l, seed X (l+v))=1 from
      (Equiv.sum_comp (Equiv.addRight v) (seed X)).trans (seed_sum hx),mul_one]
  · intro l
    rw [he]
    exact (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (seed_size hw hw' (l+v))
      (nonnegative X 12 v)).trans_eq (by rw [←sum_mul,probability hx,one_mul])
  intro l hl
  obtain ⟨j,hj,hv⟩ := Vane.level_at ht hl
  have hj' : j ∈ X := by
    by_contra ha
    change seed X j ≠ 0 at hv
    exact hv (by simp [seed,Cloud.base,ha])
  push_cast at hj
  linarith only [hj,ht j hj',gap_tri l j 0,gap_comm j l,hw]

end Fennel
end Moat
