module

public import Moat.AxialArea

/-! # One explicit mask with arbitrarily small area and arbitrarily large occupied fraction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

open Moat.Ascent Moat.Crest
variable {m : ℝ}
def thin (L : ℕ) [NeZero L] (δ H x z : ℝ) :=
  core (L:=L) (10*angular δ x z) (depth H x z)

theorem concentrated (hc : 0 < C) (hm : 0 < m) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ depth H x z*L →
      let f := thin L δ H x z
      Across.UnitMask f ∧ area f ≤ m*x^4*volume L ∧
      ∀ N (ψ : Wave (Site L)), State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L →
      kinetic ψ ≤ C^2*(x^10/z^2)*volume L →
      (N:ℝ) ≤ Spectral.mass ψ f + m*x^4*volume L := by
  filter_upwards [Crest.tune C hm] with H hH
  have h₀ : Tendsto (fun δ => 2880*δ*H) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ => 2880*δ*H) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi (0:ℝ))
  filter_upwards [hH.2,h₀.eventually_lt_const hm] with δ hδ he
  obtain ⟨hd,hd',hf⟩ := hδ
  filter_upwards [Crest.valid hH.1 hd hd',Crest.finite hc hm hH.1 hd hd' hf]
    with z hz hg x p L _ hL
  obtain ⟨h₁,h₂,_⟩ := hz x p
  have h₃ := Crest.width_pos p hd
  have h₄ := Crest.depth_pos p hH.1
  have h₅ : depth H x z ≤ (angular δ x z)^2 := by linarith
  refine ⟨core_unit (by positivity) (by linarith) (by nlinarith),
    (full_area p hd hH.1 h₁ h₂ hL).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he.le
      (by positivity)) (volume_pos L).le
  intro N ψ hψ hn hk
  exact (hg x p L hL N ψ hψ hn hk).trans (add_le_add (covers h₃ h₅ ψ) le_rfl)

end Axial
end Moat
