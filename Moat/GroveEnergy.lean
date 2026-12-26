module

public import Moat.TrayPropagator
public import Moat.TrayFront

/-! # Two transverse legs on the stencil of a single creation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Atlas Moat.Tray
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
  {x y z v : Index L} {n : ℕ} {a b d t B C D σ α η R e : ℝ}
  {P k p q : Site L} {ρ : Index L → Site L}
local notation "𝑉" => volume L
def pairSq (k p : Site L) := height k^2 + height p^2

local notation "𝒮" => (fun x : Index L => pairSq (Skein.first x) (kp x))
local notation "𝜂" => (e*α/10^9)


def activeSq (σ : ℝ) (x : Index L) := max (σ^2) (𝒮 x)

theorem compare (hs : 32*n*step L ≤ σ) (hy : Reach n x y) :
    𝒮 x ≤ 2*𝒮 y+σ^2/8 ∧ 𝒮 y ≤ 2*𝒮 x+σ^2/8 := by
  have ht := step_pos L
  have he := pow_le_pow_left₀ (by positivity) hs 2
  obtain ⟨h₁,h₂⟩ := gain_sq (first_path L) hy
  obtain ⟨k₁,k₂⟩ := gain_sq (paths L).2.1 hy
  simp only [pairSq]
  constructor
  · linarith only [he,h₁,k₁,sq_nonneg σ]
  linarith only [he,h₂,k₂,sq_nonneg σ]

theorem active (hs : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v)
    (hy : Reach n x y) :
    activeSq σ x/8 ≤ 𝒮 y ∧ 𝒮 y ≤ 3*activeSq σ x := by
  have hh := (compare hs hv).2
  obtain ⟨h,g⟩ := compare hs hy
  have hu : σ^2 ≤ activeSq σ x := le_max_left _ _
  have ht : 𝒮 x ≤ activeSq σ x := le_max_right _ _
  constructor
  · rw [activeSq,div_le_iff₀ (by norm_num)]
    exact max_le (by linarith only [hl,hh,h,sq_nonneg σ])
      (by linarith only [hl,hh,h,sq_nonneg σ])
  linarith only [g,hu,ht,sq_nonneg σ]

theorem energy2 (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v) :
    At d (Sq (4*activeSq σ x)) n (Tray.dispersion Skein.first) x ∧
      At d (Sq (constant n * (activeSq σ x/8)^2)) n 𝒮 x := by
  have hh : σ^2 ≤ activeSq σ x := le_max_left _ _
  have ha : 0 ≤ activeSq σ x := (sq_nonneg _).trans hh
  have hst := step_pos L
  have he (f : Index L → Site L) (hf : Path f) (hm : ∀ y, height (f y)^2 ≤ 𝒮 y) :
      At d (Sq (4*activeSq σ x)) n (Tray.dispersion f) x := by
    apply Tray.band hd hs hf (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hσ 2).trans hh) (by norm_num))
    exact fun y hy => (hm y).trans (((active ht hv hl hy).2).trans (by linarith only [ha]))
  have h₁ := he _ (first_path L) (fun _ => le_add_of_nonneg_right (sq_nonneg _))
  have h₂ := he _ (paths L).2.1 (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨h₁,?_⟩
  have h₄ := (h₁.times h₁).plus (h₂.times h₂)
  refine (h₄.sq_up ?_).congr ?_
  · rw [constant]
    linarith only [show 0 ≤ 4^n * (activeSq σ x)^2 by positivity]
  intro y _
  simp only [pairSq,height,sq_abs,Tray.dispersion,←sq]

theorem factor (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v) :
    At d (Sq (factorCost n/activeSq σ x)) n (fun y => Tray.dispersion Skein.first y * (𝒮 y)⁻¹) x := by
  have hp := (div_pos (step_pos L) hd).trans_le hσ
  have hx : 0 < activeSq σ x := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := energy2 hd hs hσ ht hv hl
  have hi := At.inverse (by positivity : 0 < activeSq σ x/8)
    (by unfold constant; positivity : 0 ≤ constant n) h₂ (fun y hy => (active ht hv hl hy).1)
  exact (h₁.times hi).sq_up (le_of_eq (by unfold factorCost;field_simp;ring))

end Grove
end Moat
