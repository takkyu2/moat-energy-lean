module

public import Moat.HawthornBlend

/-! # The two smooth multipliers in the low-to-high contact transfer
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hawthorn
open Moat.Chords Moat.Shear Moat.Spectral Moat.Pane Moat.Atlas
open Moat.Saffron
open Moat.Tray (Sq Ball)
open Moat.Skein (Index Step last)
open Moat.PairLog (propagator sumSq)
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 6000

variable {x y : Index L} {ρ χ ν : Index L → Site L}
local notation "𝑿" => (Cloud.part L t)
local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝜇" => Fennel.kernel L w
local notation "𝑺" => (edges L (16*e^2) h)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)
local notation "𝒜" => (1/(2*C))
local notation "𝒟" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑺₀" => (fun y : Index L => sumSq (last y) (Tray.kp y) (Tray.kq y))
local notation "𝑷" => (fun y : Index L => propagator σ (last y) (Tray.kp y) (Tray.kq y))
local notation "𝒄" => (fun y : Index L => g (momentum (last y))/𝑽 * 𝑷 y)
local notation "𝑿₀" => (𝑲 × 𝑲)

local notation "𝒉" => (√(Dahlia.density w z))
local notation "𝒵" => (Dill.total 𝒬)
local notation "𝜆" => (11000000/(w^2*𝑽))
local notation "𝒢" => Fennel.penalty C R
local notation "𝖂" => ((1/𝒵/𝒉)^2 * (4^8 * ((4^12*C^2)*𝜆^2)))
local notation "𝒑" => Saffron.Path Step
local notation "𝓩" => Fennel.nearby 𝑺 𝑩 θ o

def packet (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (w : ℝ) (μ : 𝑲 → ℝ)
    (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (k u v : 𝑲) (i : 𝑿₀) : ℝ :=
  if Fennel.nearby S b θ o i.1 then
    (1/Dill.total W/√(Dahlia.density w i.1))*(F i.2 k u*μ (u+v-i.1))
  else 0

local notation "𝔅" => (packet 𝑺 𝑩 θ o w 𝜇 𝒬 𝒟)
local notation "𝖕" => (fun y => 𝔅 (ρ y) (χ y) (ν y) (z,m))

theorem smooth (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w/100*L))
    (ht : 0 < t) (ht' : t ≤ 1) (hm : 64 ≤ d*(t*L))
    (hb : Dill.Tame C β) (hρ : 𝒑 ρ) (hχ : 𝒑 χ) (hν : 𝒑 (fun y => χ y+ν y))
    (hz : 𝓩 z) (m : 𝑲) (x : Index L) :
    At Step d (Sq 𝖂) 8 (fun y => 𝔅 (ρ y) (χ y) (ν y) (z,m)) x := by
  have h₁ := (blend (o:=o) (θ:=θ) (w:=w) ht ht' hd hm hb hρ hχ m x).shorter (m:=8) (by decide)
  have h₂ := (kernel hw hw' hd hh hν z x).shorter (m:=8) (by decide)
  refine ((h₁.times h₂).scale (1/𝒵/𝒉)).congr ?_
  intro y _
  simp only [packet,ite_eq_left hz]

theorem live (hf : ∀ m k u, 𝒟 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hw : 0 < w) (hw' : w ≤ 1) (hh : 𝔅 k u v (z,m) ≠ 0) :
    𝓩 z ∧ Dill.Zone C w θ o m k u ∧ gap z (u+v) ≤ w := by
  have hx : 𝓩 z := by by_contra hn; exact hh (by simp [packet,hn])
  refine ⟨hx,hf _ _ _ ?_,Fennel.shift (Fennel.law hw hw') ?_⟩
  · intro h
    exact hh (by simp [packet,h])
  intro h
  exact hh (by simp [packet,h])

end Hawthorn
end Moat
