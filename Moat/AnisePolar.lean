module

public import Moat.AniseExact

/-! # Polarize the cyclic sum before any absolute values
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Anise
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝕆" => Flux.outgoing m

theorem polar (σ : ℝ) (F G : Site L → Site L → Site L → E) :
    amount σ (G+F) = amount σ G + amount σ F +
      2*𝑐*total (fun k l v => (⟪G k l v,triple F k l v⟫_ℂ).re * propagator σ k l v) := by
  let H := fun k l v => (⟪G k l v,triple F k l v⟫_ℂ).re * propagator σ k l v
  have ha : total (fun k l v => (⟪triple G k l v,triple F k l v⟫_ℂ).re * propagator σ k l v) =
      3*total H := by
    have ht : total (fun k l v => (⟪triple G k l v,triple F k l v⟫_ℂ).re * propagator σ k l v) =
        total (fun k l v => H k l v + H l v k + H v k l) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
      dsimp only [H]
      rw [triple_rotate F l v k,triple_rotate F k l v,prop_rotate σ l v k,prop_rotate σ k l v]
      simp only [triple,inner_add_left,Complex.add_re,add_mul]
    rw [ht]
    have h₁ := rotate_three H
    have h₂ := rotate_three fun k l v => H l v k
    simp only [total,sum_add_distrib] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hh : ∀ k l v, triple (G+F) k l v = triple G k l v + triple F k l v := by
    intros
    simp only [triple, Pi.add_apply]
    abel
  have hb : total (fun k l v => ‖triple (G+F) k l v‖^2 * propagator σ k l v) =
      total (fun k l v => ‖triple G k l v‖^2 * propagator σ k l v) +
      2*total (fun k l v => (⟪triple G k l v,triple F k l v⟫_ℂ).re * propagator σ k l v) +
      total (fun k l v => ‖triple F k l v‖^2 * propagator σ k l v) := by
    simp only [total,hh,norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,add_mul,mul_assoc,
      sum_add_distrib,←mul_sum]
  unfold amount
  rw [hb,ha]
  unfold H
  ring

end Anise
end Moat
