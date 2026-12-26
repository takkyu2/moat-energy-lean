module

public import Moat.GroveEnergy

/-! # A two-body inverse on the active part of a localized test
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
local notation "𝒮" => (fun x : Index L => pairSq (first x) (kp x))
local notation "𝜂" => (e*α/10^9)

def inverse (σ : ℝ) (k p : Site L) := (max (σ^2) (pairSq k p))⁻¹

def transfer (σ : ℝ) (M : Index L → I → ℝ) (x : Index L) (i : I) :=
  g (momentum (first x))/𝑉 * inverse σ (first x) (kp x) * M x i

def Cut (σ : ℝ) (M : Index L → I → ℝ) := ∀ y, M y ≠ 0 → σ^2 ≤ 𝒮 y

theorem propagate {M : Index L → I → ℝ} (hd : 0 < d) (hs : step L ≤ d)
    (hσ : step L/d ≤ σ) (ht : 32*n*step L ≤ σ) (hc : Cut σ M)
    (h : At d (Ball B) n M x) :
    At d (Ball (premium n*B/𝑉^2 * inverse σ (first x) (kp x))) n
      (transfer σ M) x := by
  by_cases hl : ∃ v, Reach n x v ∧ M v ≠ 0
  · obtain ⟨v,hv,he⟩ := hl
    have h₁ := factor hd hs hσ ht hv (hc v he)
    refine (((h₁.factor h).scale_vector (1/𝑉)).ball_up ?_).congr ?_
    · exact le_of_eq (by simp only [premium,activeSq,inverse];ring)
    intro y _
    funext i
    by_cases hm : M y = 0
    · simp [transfer,hm]
    simp only [transfer,Tray.dispersion,inverse,max_eq_right (hc y hm)]
    ring
  have hb := ball_pos h
  have hp := premium_pos n
  refine At.vanish ?_ ?_ d
  · simp only [Ball,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    unfold inverse pairSq
    positivity
  intro y hy
  have hm : M y = 0 := by by_contra hn;exact hl ⟨y,hy,hn⟩
  funext i
  simp only [transfer,hm,Pi.zero_apply,mul_zero]

end Grove
end Moat
