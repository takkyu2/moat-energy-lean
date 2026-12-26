module

public import Moat.BowerArm
public import Moat.BowerList
public import Moat.CedarJoin

/-! # The selected band after the compensated exchange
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

theorem band (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h)
    (p : Thicket.Grid d α n) (hp : 𝑷)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (i : Fin n) (hiτ : Fan.width d i = τ) :
    |bandPair ψ 𝓣 o (cutoff d α e) τ (selected r w τ)| ≤ 2*𝑮*𝑪 := by
  have hd := (width_base p.pos _).trans_eq hiτ
  have hα := hiτ.symm.trans_le (p.last i)
  have hs := hp.slice hd hα
  have ht := hp.lower hd
  have ht₀ := hs.pos.trans_le ht
  have ht' : selected r w τ ≤ r*τ := min_le_left ..
  have htτ : selected r w τ ≤ τ := ht'.trans
    (mul_le_of_le_one_left hs.tau.le (by linarith only [hz.frame.2.1]))
  have hh := Bower.area hp.base.ready 8 hz.frame.pos hz.pos hW hB d α o e ht₀ htτ
    (hs.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  have hq := Bower.included 𝒳 8 𝒵 𝒴 𝒲 d α r w o e i
  rw [hiτ] at hq
  have hx : 0 ≤ 𝔸 := by have := hs.tau; positivity
  have hg := Reed.gain_pos hρ ha hb hx I
  rw [bandPair,polar eq,mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => 𝑮*𝑪) ?_) ?_
  · intro c _
    have H := moved hρ hg ha β b i₁ i₂ i₃ W₀ 𝒇 𝒈
      (Fan.leg τ (selected r w τ) ∘ Shear.turn o) (partner d α r w o e τ)
      𝑼 𝒳 8 𝒵 𝒴 𝒲 ψ (T₀ c)
    dsimp only at H
    rw [show 𝒇 + 𝒈 = 𝜈 by abel] at H
    refine (congrArg abs H).trans_le ?_
    rw [abs_mul,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left (Cedar.join (o:=o) hp hψ he hj hd hα hρ hg
      (Reed.arm_idle ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha (hi c))
      (Reed.outgoing hρ ha hb hx hq hh (hT c) β i₁ i₂ i₃ W₀ 𝒇 𝒈)) hg.le
  simp only [Fintype.sum_bool,two_mul,le_refl]

end Bower
end Moat
