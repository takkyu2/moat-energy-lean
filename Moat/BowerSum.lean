module

public import Moat.BowerWindow

/-! # Comparison of the two diagonal axial responses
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

def cost (I : Type) [Fintype I] (ρ a b B : ℝ) (ψ : Wave (Site L)) (o : Bool)
    (N j : ℕ) (h r d w τ σ₀ δ : ℝ) (S : Finset (Site L)) :=
  radial (Canopy.look o ψ) h τ (selected r w τ) +
    2*gain I ρ a b B r w τ *
      Cedar.price ψ o N j d τ r (r*τ) σ₀ h (selected r w τ) ρ δ S

theorem arc (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h)
    (p : Thicket.Grid d α n) (hp : 𝑷)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hl : Screen.Limited (joint ρ T₁) 8) (o e : Bool) (i : Fin n) :
    |bandPair ψ 𝓣 o (cutoff d α e) (Fan.width d i) r| ≤
      Bower.cost I ρ a b B ψ o N j h r d w (Fan.width d i) σ₀ δ 𝒮 := by
  have hd := width_base p.pos i
  have hs := hp.slice hd (p.last i)
  have ht := hp.lower hd
  have hu := hp.step.trans_le ht
  have hm := band (o:=o) (e:=e) hz hW hB hρ ha hb hψ he hj p hp hi hT eq i rfl
  have hc := change hψ (Bower.gate hl hz hp) o (cutoff d α e) hp.step hu
    ((min_le_left ..).trans (mul_le_of_le_one_right hs.rpos.le hs.top))
    (hp.base.scale.trans hs.ratio)
    (hp.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hc)).trans (add_le_add le_rfl hm)

theorem sum_bound (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h)
    (p : Thicket.Grid d α n) (hp : 𝑷)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hl : Screen.Limited (joint ρ T₁) 8) (hgap : 100*(s+16*r) ≤ 8*d) (o : Bool) :
    |diagonal ψ 𝓣 o d r - diagonal ψ 𝓣 o (α/8) r| ≤
      2*∑ i : Fin n, Bower.cost I ρ a b B ψ o N j h r d w (Fan.width d i) σ₀ δ 𝒮 := by
  rw [difference p (center hz hp ψ (joint ρ T₁)) hgap]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ => Bower.arc hz hW hB hρ ha hb hψ he hj p hp hi hT eq hl o true i))
    ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun i _ => Bower.arc hz hW hB hρ ha hb hψ he hj p hp hi hT eq hl o false i))

end Bower
end Moat
