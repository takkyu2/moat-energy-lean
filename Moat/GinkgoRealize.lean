module

public import Moat.GinkgoPartition
public import Moat.GinkgoMove

/-! # Four-leg pairing in the same measured space as the two and three legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 2400000

variable [Nonempty I] {A : Site L → Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝑯" => main I r S

def Off (S : Finset 𝑲) (A : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :=
  ∀ k u l v, A k u l v ≠ 0 → k ∉ S ∧ u ∉ S ∧ l ∉ S ∧ v ∉ S

omit [NeZero L] in
theorem outside (h : Off S B) (σ : ℝ) : Off S (coeff σ B) := by
  intro k u l v hv
  by_contra hn
  have ho : orbit B k u l v = 0 := orbit_zero
    (Q:=fun k u l v => ¬(k ∉ S ∧ u ∉ S ∧ l ∉ S ∧ v ∉ S))
    (fun _ _ _ _ hq => by_contra fun hh => hq (h _ _ _ _ hh))
    (fun _ _ _ _ hq ha => hq ⟨ha.2.2.2,ha.1,ha.2.1,ha.2.2.1⟩)
    (fun _ _ _ _ hq ha => hq ⟨ha.1,ha.2.2.2,ha.2.1,ha.2.2.1⟩) hn
  exact hv (by simp [coeff,ho])

variable {X : Type} [Fintype X]

def cubic (H : 𝑲 → X → ℂ) (D : 𝑲 → 𝑲 → 𝑲 → 𝑲 → Wave X) (k : 𝑲) :=
  ∑ u, ∑ l, ∑ v, put H u (put H l (put H v (D k u l v)))

theorem cubic_mode (hr : 1 < r) (h : Off S A) (ψ : Wave 𝑲) (k u l v : 𝑲) :
    ⟪put 𝑯 u (put 𝑯 l (put 𝑯 v (A k u l v))), (g (momentum k):ℂ) • record I r (mode k ψ)⟫_ℂ =
    ⟪A k u l v,(g (momentum k):ℂ) • record I r (legs ψ k u l v)⟫_ℂ := by
  by_cases hj : A k u l v = 0
  · simp [hj]
  obtain ⟨_,hu,hl,hv⟩ := h _ _ _ _ hj
  simp only [put_adj,map_smul,through I hr,high,hu,hl,hv,↓reduceIte,
    Complex.ofReal_one,one_smul,legs,PairLog.legs]

theorem realize (hr : 1 < r) (hσ : 0 < σ) (h : Off S A)
    (hs : ∀ k u l v, A k u l v ≠ 0 → σ^2 ≤ square k u l v) (ψ : Wave 𝑲) :
    (∑ k, (⟪cubic 𝑯 (coeff σ A) k,(g (momentum k):ℂ) • record I r (mode k ψ)⟫_ℂ).re) =
      four r A ψ := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  simp only [cubic,sum_inner,cubic_mode hr (outside h σ),Complex.re_sum]
  rw [four,eq_div_iff (volume_pos L).ne',eq_div_iff hl.ne']
  rw [show ∀ a : ℝ, a*𝑽*(L:ℝ) = (L:ℝ)*𝑽*a from fun _ => by ring]
  exact exact_weight (B:=A) (G:=fun k u l v => record I r (legs ψ k u l v)) hσ hs
    (fun k u l v => congrArg (record I r) (cycle ψ k u l v).symm)
    (fun k u l v => congrArg (record I r) (PairLog.legs_rotate (mode k ψ) u l v))

end Ginkgo
end Moat
