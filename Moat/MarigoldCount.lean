module

public import Moat.KelpBound
public import Moat.FennelFiber
public import Moat.GinkgoRow

/-! # Disk and shell counts for the marked pair of legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Marigold

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

open Moat.Kelp Moat.Pane Moat.Shear
variable {A : Family L} {M p₀ y : ℝ}
local notation "𝑫₀" => (36*(2*r)^2*𝑽)
local notation "𝑴" => (𝑫₀*(8*r*𝑽)*(𝑽*M))
local notation "𝑭" => (Kelp.packet a μ W F H)

theorem row (hr : 0 < r) (hh : 2*r ≤ 1/2) (hl : 1 ≤ r*L)
    (h : ∀ K k u m j, A K k u (m,j) ≠ 0 → gap k m ≤ r) (K k u : 𝑲) :
    (∑ m, Kelp.gate A K m k u) ≤ 𝑫₀ := by
  have hc := Fennel.count hr hh (by linarith only [hl] : 1 ≤ 2*r*L) k
  rw [←sum_subset (subset_univ (Fennel.ball r k)) (fun m _ hm => ?_)]
  · exact (sum_le_sum (g:=fun _ => (1:ℝ)) (fun m _ => by unfold Kelp.gate;split <;> norm_num)).trans
      (by simpa using hc)
  unfold Kelp.gate
  split
  · next h₁ =>
      obtain ⟨j,hj⟩ := h₁
      exact (hm (mem_filter.mpr ⟨mem_univ _,(gap_comm m k).trans_le (h K k u m j hj)⟩)).elim
  rfl

theorem free (h : 0 < σ) (k u P : 𝑲) :
    ∑ l, Ginkgo.prop σ k u l (P-l) ≤ 𝑽*Lime.direct σ P u := by
  refine (sum_le_sum fun l _ => Ginkgo.reduce h k u l (P-l)).trans_eq ?_
  rw [Lime.direct,mul_div_cancel₀ _ (volume_pos L).ne']

theorem column (hr : 0 < r) (hh : 2*r ≤ 1/2) (hl : 1 ≤ r*L)
    (hM : 0 ≤ M) (hσ : 0 < σ)
    (h : ∀ K k u m j, A K k u (m,j) ≠ 0 →
      gap k m ≤ r ∧ height u ≤ r ∧ Lime.direct σ (K-(k+u)) u ≤ M)
    (K m : 𝑲) :
    (∑ k, ∑ u, (∑ l, Ginkgo.prop σ k u l (K-(k+u)-l))*Kelp.gate A K m k u) ≤ 𝑴 := by
  have hv := volume_pos L
  have hd := Fennel.count hr hh (by linarith only [hl] : 1 ≤ 2*r*L) m
  have hs := shell_card hr.le hl
  let T := Fennel.ball r m ×ˢ shell L r
  have ht : (T.card:ℝ) ≤ 𝑫₀*(8*r*𝑽) := by
    dsimp only [T]
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hd hs (Nat.cast_nonneg _) (by positivity)
  rw [←Fintype.sum_prod_type' (fun k u => (∑ l, Ginkgo.prop σ k u l (K-(k+u)-l))*Kelp.gate A K m k u)]
  rw [←sum_subset (subset_univ T) (fun i _ hi => ?_)]
  · refine (sum_le_sum (g:=fun _ => 𝑽*M) fun i _ => ?_).trans ?_
    · unfold Kelp.gate
      split
      · next h₁ =>
          obtain ⟨j,hj⟩ := h₁
          rw [mul_one]
          exact (free hσ ..).trans (mul_le_mul_of_nonneg_left (h K i.1 i.2 m j hj).2.2 hv.le)
      rw [mul_zero]
      positivity
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  unfold Kelp.gate
  split
  · next h₁ =>
      obtain ⟨j,hj⟩ := h₁
      obtain ⟨hk,hu,_⟩ := h K i.1 i.2 m j hj
      exact (hi (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,mem_shell.mpr hu⟩)).elim
  rw [mul_zero]

end Marigold
end Moat
