module

public import Moat.MeadowRead

/-! # Inclusion and exclusion at the two angular endpoints
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


theorem self (hα : 0 < α) (hα' : α ≤ 1/16) (hh : h ≤ 1/4)
    (hk : k ∈ shell L h) : near α k * near α (turn L k) = 0 := by
  by_contra hn
  have hx : Axial.cap α h false k ≠ 0 := by
    change cut (shell L h) (near α) k ≠ 0
    rw [cut,ite_eq_left hk]
    exact left_ne_zero_of_mul hn
  have hy : Axial.cap α h true k ≠ 0 := by
    change cut (shell L h) (near α ∘ turn L) k ≠ 0
    rw [cut,ite_eq_left hk]
    exact right_ne_zero_of_mul hn
  have he := Axial.separate hα (by linarith only [hα']) hh hx hy
  rw [show gap k k = 0 by simp [gap,stepDist]] at he
  norm_num at he

theorem inclusion (hα : 0 < α) (hα' : α ≤ 1/16) (hh : h ≤ 1/4)
    (hs : 18*s ≤ 1/4) (hk : k ∈ shell L h) (hq : q ∈ shell L h)
    (hp : gap (k+q) 0 ≤ 18*s) :
    EdgeMask.remote α k * EdgeMask.remote α q + 1 =
      EdgeMask.away α true k*EdgeMask.away α true q +
      EdgeMask.away α false k*EdgeMask.away α false q := by
  have hh₀ : EdgeMask.away α false k = 1 ∧ EdgeMask.away α false q = 1 ∨
      EdgeMask.away α true k = 1 ∧ EdgeMask.away α true q = 1 := by
    by_cases h₁ : near α k = 0
    · by_cases h₂ : near α q = 0
      · left
        exact ⟨sub_eq_self.mpr h₁,sub_eq_self.mpr h₂⟩
      right
      have hf := apart hα hα' hα hα' hh hs hq (show gap (q+k) 0 ≤ 18*s by rw [add_comm];exact hp)
      exact ⟨sub_eq_self.mpr ((mul_eq_zero.mp hf).resolve_left h₂),
        sub_eq_self.mpr ((mul_eq_zero.mp (self hα hα' hh hq)).resolve_left h₂)⟩
    right
    exact ⟨sub_eq_self.mpr ((mul_eq_zero.mp (self hα hα' hh hk)).resolve_left h₁),
      sub_eq_self.mpr ((mul_eq_zero.mp (apart hα hα' hα hα' hh hs hk hp)).resolve_left h₁)⟩
  rcases hh₀ with he|he <;> simp [EdgeMask.remote,he,add_comm]

theorem cut_edge (o : Bool) (α h : ℝ) :
    Thicket.edge L o (α/8) h = cut (shell L h) (EdgeMask.away α o) := by
  have hh : 8*(α/8)=α := by ring
  cases o
  · funext k
    change cut (shell L h) (far (α/8)) k = _
    simp only [cut,far,hh]
    rfl
  change outerCut L (α/8) h ∘ turn L = _
  rw [outerCut,Reed.turn_cut]
  funext k
  simp only [cut,Function.comp_apply,far,hh]
  rfl

end Meadow
end Moat
