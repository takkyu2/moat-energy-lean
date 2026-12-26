module

public import Moat.ThicketTest

/-! # The recorded contribution of a selected annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Thicket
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
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => list 𝒵 𝒴 𝒲 d α r w n

def applied (ρ β b : ℝ) (i₁ i₂ i₃ : I) (W₀ : Finset (Site L)) (f g : Site L → ℝ)
    {K : Type} [Fintype K] (U : K → Site L → ℝ) (ha : 0 < a)
    (T₀ : Bool → Mirror.Test I L) :=
  Escort.applyTo (Escort.send ρ β b i₁ i₂ i₃ W₀ f g U ha i₁ f +
    Escort.send ρ β b i₁ i₂ i₃ W₀ f g U ha i₂ g) T₀

def bandPair (ψ : Wave (Site L)) (T : Tag L) (o : Bool) (θ τ t : ℝ) :=
  P ψ T (Fan.leg τ t ∘ Shear.turn o) (peer θ τ t ∘ Shear.turn o)

def gain (I : Type) [Fintype I] (ρ a b B r w τ : ℝ) :=
  Reed.gain I ρ a b (B*(128000*τ*selected r w τ))

theorem addition (d u v : ℝ) :
    Axial.core (L:=L) d u + Twin.outer d u v = Axial.core d v := by
  funext k
  rw [Pi.add_apply,Twin.outer]
  ring

theorem small (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h)
    (p : Grid d α n) (hr : r^2 ≤ d^3)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (o e : Bool) (i : Fin n) (hiτ : Fan.width d i = τ)
    (hs : Spoke.Slice L h (r*τ) r d τ) (ht : h ≤ selected r w τ) (hv : selected r w τ ≤ v) :
    |bandPair ψ (Sieve.mask 𝜎 (joint ρ T₁)) o (cutoff d α e) τ (selected r w τ)| ≤
      2*gain I ρ a b B r w τ *
        Canopy.price (Canopy.look o ψ) N j h r d τ (selected r w τ) := by
  have ht₀ := hs.pos.trans_le ht
  have ht' : selected r w τ ≤ r*τ := min_le_left ..
  have htτ : selected r w τ ≤ τ := ht'.trans
    (mul_le_of_le_one_left hs.tau.le (by linarith only [hz.frame.2.1]))
  have hh := area hz.frame.pos hz.pos hW hB d α o e ht₀ htτ
    (hs.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  have hq := included 𝒵 𝒴 𝒲 d α r w o e i
  rw [hiτ] at hq
  have hx : 0 ≤ B*(128000*τ*selected r w τ) := by have := hs.tau; positivity
  have hg := Reed.gain_pos hρ ha hb hx I
  rw [bandPair,polar eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_assoc]
  refine le_trans (sum_le_sum (g:=fun _ => gain I ρ a b B r w τ *
      Canopy.price (Canopy.look o ψ) N j h r d τ (selected r w τ)) ?_) ?_
  · intro c _
    obtain ⟨M,hM,hm⟩ := Reed.result hρ ha hb hx hq hh (hi c) (hT c) β i₁ i₂ i₃ W₀ 𝒇 𝒈
      (Fan.leg τ (selected r w τ) ∘ Shear.turn o) ψ
    rw [addition] at hm
    refine (congrArg abs hm).trans_le ?_
    rw [abs_mul,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left (Canopy.axis hψ hM hz.frame hs he hj
      ((width_base p.pos _).trans_eq hiτ) hr (hiτ ▸ (p.last i).trans p.small) ht ht' hv o) hg.le
  simp only [Fintype.sum_bool,two_mul,le_refl]

end Thicket
end Moat
