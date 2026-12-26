module

public import Moat.TrayRange
public import Moat.TrayPhase

/-! # The three-particle energy is comparable throughout every active stencil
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
variable {ρ : Index L → Site L} {v : Index L}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))

def levelSq (σ : ℝ) (x : Index L) := max (σ^2) (𝒮 x)

theorem gain_sq (hp : Path ρ) (hy : Reach n x y) :
    height (ρ x)^2 ≤ 2*height (ρ y)^2+2*(4*n*step L)^2 ∧
      height (ρ y)^2 ≤ 2*height (ρ x)^2+2*(4*n*step L)^2 := by
  obtain ⟨h,g⟩ := shell_move hp hy
  exact ⟨(pow_le_pow_left₀ (height_nonneg _) h 2).trans (sq_add le_rfl le_rfl),
    (pow_le_pow_left₀ (height_nonneg _) g 2).trans (sq_add le_rfl le_rfl)⟩

theorem compare (hs : 32*n*step L ≤ σ) (hy : Reach n x y) :
    𝒮 x ≤ 2*𝒮 y+σ^2/8 ∧ 𝒮 y ≤ 2*𝒮 x+σ^2/8 := by
  have ht := step_pos L
  have he := pow_le_pow_left₀ (by positivity) hs 2
  obtain ⟨h₁,h₂⟩ := gain_sq (last_path L) hy
  obtain ⟨k₁,k₂⟩ := gain_sq (paths L).2.1 hy
  obtain ⟨q₁,q₂⟩ := gain_sq (paths L).2.2.1 hy
  simp only [PairLog.sumSq]
  constructor
  · linarith only [he,h₁,k₁,q₁,sq_nonneg σ]
  linarith only [he,h₂,k₂,q₂,sq_nonneg σ]

theorem active (hs : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v)
    (hy : Reach n x y) :
    levelSq σ x/8 ≤ 𝒮 y ∧ 𝒮 y ≤ 3*levelSq σ x := by
  have hh := (compare hs hv).2
  obtain ⟨h,g⟩ := compare hs hy
  have hu : σ^2 ≤ levelSq σ x := le_max_left _ _
  have ht : 𝒮 x ≤ levelSq σ x := le_max_right _ _
  constructor
  · rw [levelSq,div_le_iff₀ (by norm_num)]
    exact max_le (by linarith only [hl,hh,h,sq_nonneg σ])
      (by linarith only [hl,hh,h,sq_nonneg σ])
  linarith only [g,hu,ht,sq_nonneg σ]

theorem components (x : Index L) :
    height (last x)^2 ≤ 𝒮 x ∧ height (kp x)^2 ≤ 𝒮 x ∧ height (kq x)^2 ≤ 𝒮 x := by
  simp only [PairLog.sumSq]
  constructor
  · linarith only [sq_nonneg (height (kp x)),sq_nonneg (height (kq x))]
  exact ⟨by linarith only [sq_nonneg (height (last x)),sq_nonneg (height (kq x))],
    by linarith only [sq_nonneg (height (last x)),sq_nonneg (height (kp x))]⟩

end Tray
end Moat
