module

public import Moat.CedarVector

/-! # Both kinetic legs of the smooth band avoid the depleted-field exclusion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar

open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k p q i : Site L}
    {θ τ r b d u σ h t e R α η a c ε : ℝ} {o : Bool}
    {f g₀ : Site L → ℝ} {H F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L u
local notation "𝒵" => pieces L r
local notation "𝚫" => (2*((6:ℕ):ℝ)*u)

variable {n : ℕ} (s : Layout L θ τ r b u σ)
local notation "𝒟" => strip L θ σ b
local notation "𝒜" => high L θ u σ b
local notation "𝓕" => front L r τ b o
local notation "𝓗" => smooth L r τ b u o
local notation "𝜈" => sleeve L θ u σ

local notation "𝓔" => mismatch L θ u σ b
local notation "𝓓" => (front L r τ b o - smooth L r τ b u o)
local notation "𝓑" => shell L (3*b)

variable {δ h₀ ω G : ℝ} {I : Type} [Fintype I] [Nonempty I]
    {V : Site L → Mirror.Test I L}
local notation "𝒮" => edges L (16*δ^2) h₀
local notation "𝜂" => (e*(τ/4)/10^9)
local notation "𝓜" => Grove.Mesh L 6 d e (τ/4) (3*b) R σ

omit [NeZero L] in
theorem axes (hp : height p ≤ 1/4) (hτ : τ ≤ 1/64)
    (h₁ : τ/2 ≤ jac o p) (h₂ : jac o p ≤ 9*τ) (c : Bool) : τ/2 ≤ jac c p := by
  by_cases h : c = o
  · rwa [h]
  have hu : height (turn o p) ≤ 1/4 := (turn_height o _).trans_le hp
  have hm := axial_cos (η:=1/2) hu (by
    change jac o p ≤ _;linarith only [h₂,hτ]) (by norm_num) le_rfl
  have he : jac c p = |Chords.s (turn o p).1| := by
    cases o <;> cases c <;> first | rfl | contradiction
  have ht := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at ht
  have hv : 1/2 ≤ |Chords.s (turn o p).1| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [ht,cs (turn o p).1]
  rw [he]
  linarith only [hv,hτ]

include s

theorem visible (hτ : τ ≤ 1/64) (hd : 0 < δ) (hr : h₀ ≤ δ^2) (ht : h₀ ≤ σ)
    (ha : 40*δ < τ) (hη : 24*θ ≤ 𝜂) (hg : 𝓜)
    (hk : 𝒜 k ≠ 0) (hp : 𝓗 i p ≠ 0) :
    (∃ o, Compass.Pair (τ/4) 𝜂 (3*b) o (k+p) k p) ∧
      k ∉ 𝒮 ∧ p ∉ 𝒮 ∧ σ^2 ≤ Grove.pairSq k p := by
  obtain ⟨h₀',h₁,j,hj⟩ := high_active s hk
  obtain ⟨h₂,_,h₃,h₄⟩ := smooth_live s hp
  have hx := axes (h₂.trans (by linarith only [s.bound,s.short])) hτ h₃ h₄
  have he : |Chords.c (turn j k).1| ≤ 𝜂/4 :=
    axial_cos ((turn_height j k).trans_le h₁) (by
      change jac j k ≤ _;linarith only [hj,hη,s.scale,s.frame.1])
      (by linarith only [hη,s.bound,s.scale,s.frame.1])
      (by linarith only [hg.grid.unit])
  refine ⟨⟨j,h₁,h₂,?_,?_,he,?_⟩,?_,?_,?_⟩
  · rw [gap_zero];linarith only [s.pos,s.depth]
  · linarith only [hj,hη,s.frame.1,s.scale]
  · linarith only [hx j]
  · intro hn
    exact h₀'.not_ge ((Vane.near_tip hd hr hn).1.trans ht)
  · intro hn
    obtain ⟨_,l,hℓ⟩ := Vane.near_tip hd hr hn
    linarith only [hx l,hℓ,ha]
  exact (pow_le_pow_left₀ s.pos.le h₀'.le 2).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem signal (hτ : τ ≤ 1/64) (hd : 0 < δ) (hr : h₀ ≤ δ^2) (ht : h₀ ≤ σ)
    (ha : 40*δ < τ) (hη : 24*θ ≤ 𝜂) (hg : 𝓜)
    (hl : 64 ≤ d*(u*L)) (hw : 1 < ω) (hψ : ‖ψ‖ = 1)
    (hG : 0 ≤ G) (hi : ∀ j y, Mirror.idle ω (V j y))
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) :
    |Grove.response ω V ψ 𝒜 𝓗| ≤
      2*(√(Grove.normCost ω (Grove.cost (τ/4) σ) G d 𝒮 ψ)*√(kinetic ψ)) := by
  have hh : 1 ≤ d*L := by
    have he := mul_le_of_le_one_left (show 0 ≤ d*L from mul_nonneg hg.step_pos.le
      (Nat.cast_nonneg _)) (by linarith only [s.small] : u ≤ 1)
    linarith only [hl,he]
  obtain ⟨hf,hH⟩ := regular (o:=o) s hg.step_pos hl
  exact Grove.signal hg (fun _ _ _ => visible s hτ hd hr ht ha hη hg)
    hf hH hw hh hψ hG hi hV

end Cedar
end Moat
