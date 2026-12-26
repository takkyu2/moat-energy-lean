module

public import Moat.BowerBand
public import Moat.VaneWindow
public import Moat.ThicketSum

/-! # Locality and the inexpensive norm of the total momentum filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bower
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

open Moat.Mirror
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {U : Tag L}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
open Moat.Thicket
variable {σ₀ μ E R₀ y δ₀ h₀ : ℝ}
local notation "𝒳" => Cloud.part L μ
local notation "𝜎" => Vane.window 𝒳 8 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝜈" => Cedar.sleeve L d μ σ₀
local notation "𝒈" => (𝜈 - 𝒇)
local notation "𝑼" => Bower.list 𝒳 8 𝒵 𝒴 𝒲 d α r w n
local notation "𝑷" => Cedar.Bands L d r μ σ₀ w δ E R₀ δ₀ h₀ y h α
local notation "𝒮" => edges L (16*δ₀^2) h₀
local notation "𝓣" => Sieve.mask 𝜎 (joint ρ T₁)
local notation "𝔸" => (B*(128000*τ*selected r w τ))
local notation "𝑮" => gain I ρ a b B r w τ
local notation "𝑪" => Cedar.price ψ o N j d τ r (r*τ) σ₀ h (selected r w τ) ρ δ 𝒮

theorem cheap (hz : Plateau.Window r s ξ 𝒵) (hp : 𝑷) (x : Site L) :
    ∑ y, ‖packet 𝜎 x y‖ ≤ 2 := by
  have hv : 0 < (((𝒳).image Neg.neg).card:ℝ) := by
    rw [card_image_of_injective _ neg_injective];exact hp.base.ready
  rw [Vane.window,Vane.reverse]
  refine (sum_le_sum fun y _ => ?_).trans (Plateau.sum_norm hz x)
  rw [Cloud.soften_packet,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (Cloud.brick_le hv x y))

theorem gate (hu : Screen.Limited T 8) (hz : Plateau.Window r s ξ 𝒵) (hp : 𝑷) :
    Screen.Limited (Sieve.mask 𝜎 T) 16 := by
  constructor
  · intro x f φ
    simp only [Sieve.mask,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,hu.1 _ _ _]
  intro x φ
  have hn := (norm_nonneg _).trans (hu.2 x φ)
  rw [Sieve.mask,LinearMap.sum_apply,show 16*‖φ‖ = 2*(8*‖φ‖) by ring]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (cheap hz hp x) hn))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [LinearMap.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hu.2 y _) (norm_nonneg _)

theorem center (hz : Plateau.Window r s ξ 𝒵) (hp : 𝑷) (ψ : Wave (Site L)) (T : Tag L) :
    Bridge.Centered ψ (Sieve.mask 𝜎 T) (s+16*r) := by
  intro k l he
  rw [Sieve.atom] at he
  have hu := le_of_not_gt fun hn => left_ne_zero_of_mul he
    ((Vane.values hz hp.base.ready hp.base.near 8).2.2 _ hn)
  norm_num at hu
  linarith only [hu,hz.wide,hz.frame.1,hp.base.motion,hp.base.bound,hp.base.smooth]

end Bower
end Moat
