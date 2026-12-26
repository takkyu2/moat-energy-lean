module

public import Moat.AnisePolar

/-! # The signed exchange of the endpoint with the returning mode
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

def signed (σ : ℝ) (W U : Site L → Site L → E) :=
  𝑐*total (fun k l v => (⟪W (k+l) v,U (l+v) k⟫_ℂ).re * propagator σ k l v)

omit [NeZero L] in
theorem legs (hd : ∀ P v, W P v ≠ 0 → U P v = 0)
    (hm : ∀ k l v, W (k+l) v ≠ 0 → U (l+v) k ≠ 0 →
      m k l = -1 ∧ m l k = -1 ∧ m l v = -1 ∧ m v l = -1) (k l v : Site L) :
    ⟪𝕆 W k l v,triple (𝕆 U) k l v⟫_ℂ =
      ⟪W (k+l) v,U (l+v) k⟫_ℂ + ⟪W (l+k) v,U (k+v) l⟫_ℂ := by
  rw [triple,inner_add_right,inner_add_right]
  by_cases hw : W (k+l) v = 0
  · simp [Flux.outgoing,add_comm l k,hw]
  have h₀ : 𝕆 U k l v = 0 := by simp [Flux.outgoing,hd _ _ hw]
  rw [h₀,inner_zero_right,zero_add]
  congr 1
  · by_cases hu : U (l+v) k = 0
    · simp [Flux.outgoing,hu]
    obtain ⟨h₁,-,h₂,-⟩ := hm _ _ _ hw hu
    simp [Flux.outgoing,h₁,h₂]
  · by_cases hu : U (k+v) l = 0
    · simp [Flux.outgoing,add_comm v k,hu]
    have hw' : W (l+k) v ≠ 0 := by rwa [add_comm]
    obtain ⟨-,h₃,-,h₂⟩ := hm _ _ _ hw' hu
    simp [Flux.outgoing,h₃,h₂,add_comm v k,add_comm l k]

theorem split (σ : ℝ) (hd : ∀ P v, W P v ≠ 0 → U P v = 0)
    (hm : ∀ k l v, W (k+l) v ≠ 0 → U (l+v) k ≠ 0 →
      m k l = -1 ∧ m l k = -1 ∧ m l v = -1 ∧ m v l = -1) :
    amount σ (𝕆 (U+W)) = amount σ (𝕆 U) + amount σ (𝕆 W) + 4*signed σ W U := by
  let H := fun k l v => (⟪W (k+l) v,U (l+v) k⟫_ℂ).re * propagator σ k l v
  have ht : total (fun k l v => (⟪𝕆 W k l v,triple (𝕆 U) k l v⟫_ℂ).re * propagator σ k l v) =
      2*total H := by
    have hh : total (fun k l v => H l k v) = total H := sum_comm
    have h₁ : total (fun k l v => (⟪𝕆 W k l v,triple (𝕆 U) k l v⟫_ℂ).re * propagator σ k l v) =
        total (fun k l v => H k l v + H l k v) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
      dsimp only
      rw [legs hd hm,Complex.add_re,add_mul]
      simp only [H,propagator,sumSq,add_comm (height l^2) (height k^2)]
    rw [h₁]
    simp only [total,sum_add_distrib] at hh ⊢
    linarith only [hh]
  have he : 𝕆 (U+W) = 𝕆 W + 𝕆 U := by
    funext k l v
    simp only [Flux.outgoing,Pi.add_apply,smul_add,add_comm]
  rw [he,polar,ht,signed]
  unfold H
  ring

end Anise
end Moat
