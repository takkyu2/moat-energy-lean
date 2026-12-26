module

public import Moat.MarigoldPrice
public import Moat.KelpMixed

/-! # Operator bound for the smoothed four-body coefficient in every fiber
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Marigold

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

open Moat.Kelp Moat.Pane Moat.Shear
variable {A : Family L} {M p₀ y : ℝ}
local notation "𝑫₀" => (36*(2*r)^2*𝑽)
local notation "𝑴" => (𝑫₀*(8*r*𝑽)*(𝑽*M))
local notation "𝑭" => (Kelp.packet a μ W F H)

local notation "𝑺" => Ribbon.Scale x₀ L (p₀^6) (1/p₀) w
local notation "𝜶" => (1/(2*C))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝑶" => packet a 𝜇 W F 𝑷
local notation "𝑻" => (16*(R*w))
local notation "𝑹" => (10*C*w)

local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝘾" => (4^12*(4^12*C^2))
local notation "𝕯" => (220*((Kelp.scale a 𝒬)^2*𝘾))
local notation "𝖉" => (36*(2*𝑹)^2*𝑽)
local notation "𝖒" => (𝖉*(8*𝑹*𝑽)*(𝑽*(fee C p₀*y^2)))

local notation "𝓔" => (packet a 𝜇 𝒬 𝑫 𝑷)

theorem matrix (h : 𝑺) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hb : Dill.Tame C β) (hR : 2*C ≤ R) (ha : p₀^6 ≤ 𝜶) (hr : 16*R ≤ 1/p₀)
    (hσ : 0 < σ) (hσ' : σ ≤ w/(2*C))
    (hθ : 0 < θ) (ht : θ^2 ≤ R*w) (hu : w ≤ θ)
    (he : 𝑻 ≤ x₀^360) (hj : 3*θ ≤ x₀^360)
    (hw : w ≤ 1) (hy : 1 ≤ y^2) (ho : log (1/w) ≤ 1000*y^2)
    (hf : ∀ m k u, 𝑫 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hd : 0 < d) (hs : step L ≤ d) (hs' : step L/d ≤ σ) (ht₁ : 32*(12:ℕ)*step L ≤ σ)
    (hh : 64 ≤ d*(w/100*L)) (ht₂ : 0 < t) (ht₃ : t ≤ 1) (hm : 64 ≤ d*(t*L))
    (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬) (hZ : Frame b Z)
    (hx : 2*𝑹 ≤ 1/2) (hx' : 1 ≤ 𝑹*L)
    (ha' : 0 < a) (ha₁ : w^2*y^2 = a) :
    Verbena.Wide d (cost C p₀ δ*(w/a)) 12 (Kelp.table σ 𝓔) := by
  have hv := volume_pos L
  have hc := hb.pos
  have hw₀ := h.width
  have h₀ : 0 ≤ fee C p₀*y^2 := by unfold fee;positivity
  have hr₀ : 0 < 𝑹 := by positivity
  have hg (K k u m : 𝑲) (j : 𝑱) (h₁ : 𝓔 K k u (m,j) ≠ 0) :=
    lead h hp hp' hb.one hR ha hr hσ hσ' hθ ht hu he hj hw hy ho hf h₁
  refine Chive.Control.mono ?_ (price hw₀ ha' hδ hW hc.le ha₁)
  refine Kelp.bound hd hs hσ hs' ht₁ ?_ ?_ (by positivity) (by positivity)
    (row hr₀ hx hx' (fun K k u m j h₁ => (hg K k u m j h₁).2.1))
    (column hr₀ hx hx' h₀ hσ (fun K k u m j h₁ => (hg K k u m j h₁).2))
  · rintro K k u ⟨m,j⟩ h₁
    exact (hg K k u m j h₁).1
  intro x m
  exact Kelp.twelve fun hρ hχ => Kelp.mixed hw₀ hw hd hh ht₂ ht₃ hm
    (Aster.window_sq hZ (R*w) θ o) hb hρ hχ m x

end Marigold
end Moat
