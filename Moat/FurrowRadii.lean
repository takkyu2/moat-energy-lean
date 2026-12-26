module

public import Moat.QuillFacts

/-! # Exact radial multiplier for the smoothed remote mask
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

def ratio (X : Finset (Site L)) (n : ℕ) (α T : ℝ) (k : Site L) :=
  if broad X n α k = 0 then Cloud.base (shell L T) k
  else far X n α T k / broad X n α k

theorem broad_unit (X : Finset (Site L)) (n : ℕ) (α : ℝ) :
    UnitMask (broad X n α) := level_unit (remote_unit _) _ _

theorem far_le (X : Finset (Site L)) (n : ℕ) (α T : ℝ) (k : Site L) :
    far X n α T k ≤ broad X n α k := by
  rw [Vane.far,broad,Tray.integrate,Tray.integrate]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Tray.nonnegative ..)
  exact mul_le_of_le_one_right (remote_unit _ _).1 (Cloud.base_unit _ _).2

theorem ratio_unit (X : Finset (Site L)) (n : ℕ) (α T : ℝ) :
    UnitMask (ratio X n α T) := by
  intro k
  rw [ratio]
  split
  · exact Cloud.base_unit _ _
  next h =>
    have hh := (broad_unit X n α k).1.lt_of_ne (Ne.symm h)
    exact ⟨div_nonneg (far_unit _ _ _ _ _).1 hh.le,(div_le_one hh).mpr (far_le ..)⟩

theorem recover (X : Finset (Site L)) (n : ℕ) (α T : ℝ) (k : Site L) :
    ratio X n α T k * broad X n α k = far X n α T k := by
  rw [ratio]
  split
  next h =>
    rw [h,mul_zero]
    exact le_antisymm (far_unit _ _ _ _ _).1 ((far_le ..).trans h.le)
  next h => rw [div_mul_cancel₀ _ h]

theorem ratio_one (ht : ∀ x ∈ X, gap x 0 ≤ u) (hu : 0 ≤ u)
    (hk : height k + 𝚫 ≤ T) (α : ℝ) : ratio X n α T k = 1 := by
  have he : far X n α T k = broad X n α k := by
    refine level_congr ht ?_
    intro p hp
    have hp' : p ∈ shell L T := mem_shell.mpr (show height p ≤ T by
      linarith only [change_g p k,hp,hk])
    simp [Cloud.base,hp']
  rw [ratio]
  split
  · have hi : k ∈ shell L T := mem_shell.mpr ((le_add_of_nonneg_right (by positivity)).trans hk)
    simp [Cloud.base,hi]
  next h => rw [he,div_self h]

theorem ratio_live (ht : ∀ x ∈ X, gap x 0 ≤ u) (hu : 0 ≤ u)
    (hk : ratio X n α T k ≠ 0) : height k ≤ T + 𝚫 := by
  rw [ratio] at hk
  split at hk
  · have hh : k ∈ shell L T := by by_contra h;exact hk (by simp [Cloud.base,h])
    exact (mem_shell.mp hh).trans (le_add_of_nonneg_right (by positivity))
  have hn : far X n α T k ≠ 0 := fun h => hk (by rw [h,zero_div])
  obtain ⟨l,hl,he⟩ := level_at ht hn
  have h₂ : l ∈ shell L T := by
    by_contra hn; exact he (by simp [Cloud.base,hn])
  have h₃ : height l ≤ T := mem_shell.mp h₂
  linarith only [h₃,hl,gap_comm l k,change_g k l]

end Furrow
end Moat
