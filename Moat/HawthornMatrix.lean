module

public import Moat.HawthornFiber
public import Moat.ChiveTwo

/-! # The three cyclic placements of the displaced trimer and their joint operator bound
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

local notation "𝔎" => (gain C R δ / 𝑽^2)
local notation "𝓧" => (Fennel.cap L w (gain C R δ / 𝑽^2))
local notation "𝓡" => (10*C)
local notation "𝒑" => Saffron.Path Step
local notation "𝓩" => Fennel.nearby 𝑺 𝑩 θ o

local notation "𝔅" => (packet 𝑺 𝑩 θ o w 𝜇 𝒬 𝒟)
local notation "𝖕" => (fun y => 𝔅 (ρ y) (χ y) (ν y) (z,m))

local notation "𝔃" => (fun y => 𝒄 y*𝖕 y)

local notation "𝓊" => (Fennel.quota (10*C) (gain C R δ)*w)

local notation "𝒌" => (last (L:=L))
local notation "𝒍" => (Tray.kp (L:=L))
local notation "𝒗" => (Tray.kq (L:=L))

def turn (K : 𝑲) : 𝑿₀ ≃ 𝑿₀ where
  toFun y := (y.2,K-(y.1+y.2))
  invFun y := (K-(y.1+y.2),y.1)
  left_inv := by rintro ⟨u,v⟩; simp only [Prod.mk.injEq]; exact ⟨by abel,trivial⟩
  right_inv := by rintro ⟨u,v⟩; simp only [Prod.mk.injEq]; exact ⟨trivial,by abel⟩

def table (σ : ℝ) (A : 𝑲 → 𝑲 → 𝑲 → 𝑿₀ → ℝ) : Skein.Symbol L 𝑿₀ :=
  fun y i =>
    ((g (momentum (last y))/𝑽 * propagator σ (last y) (Tray.kp y) (Tray.kq y) *
      (A (last y) (Tray.kp y) (Tray.kq y) i +
       A (Tray.kp y) (Tray.kq y) (last y) i +
       A (Tray.kq y) (last y) (Tray.kp y) i) : ℝ) : ℂ)

def cost (C R δ w : ℝ) := 10*(Fennel.quota (10*C) (gain C R δ)*w)

theorem matrix (hb : Dill.Tame C β) (hR : 2*C ≤ R) (hw : 0 < w) (hw' : w ≤ 1)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hl : h ≤ e^2) (hl' : h ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hσ : 0 < σ) (hσ' : σ ≤ w) (hw₀ : σ ≤ w/(2*C)) (hp : 32*8*step L ≤ σ)
    (hf : ∀ m k u, 𝒟 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hd : 0 < d) (hs : step L ≤ d) (hs' : step L/d ≤ σ)
    (hh : 64 ≤ d*(w/100*L)) (ht₀ : 0 < t) (ht₁ : t ≤ 1) (hm : 64 ≤ d*(t*L))
    (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hx : 2*(𝓡*w) ≤ 1/2) (hx' : 1 ≤ 𝓡*w*L) :
    Skein.Wide d (cost C R δ w) 8 (table σ 𝔅) := by
  have ha := route (ρ:=𝒌) (χ:=𝒍) (ν:=𝒗)
    hb hR hw hw' hθ he ht hl hl' h₀ h₁ hσ hσ' hw₀ hp hf
    (Skein.last_path L) (Tray.paths L).2.1 (Tray.paths L).2.2.2.2.1
    (fun _ => rfl) (by intro y; simp only [Skein.last,Tray.kp,Tray.kq]; abel)
    hd hs hs' hh ht₀ ht₁ hm hδ hW hx hx' (by
      intro K
      refine ⟨turn K,fun y => ⟨?_,rfl⟩⟩
      change K-(y.2+(K-(y.1+y.2))) = y.1
      abel)
  have hb' := route (ρ:=𝒍) (χ:=𝒗) (ν:=𝒌)
    hb hR hw hw' hθ he ht hl hl' h₀ h₁ hσ hσ' hw₀ hp hf
    (Tray.paths L).2.1 (Tray.paths L).2.2.1 (Tray.paths L).2.2.2.2.2
    (by intro y; simp only [sumSq]; ring) (by intro y; simp only [Skein.last,Tray.kp,Tray.kq]; abel)
    hd hs hs' hh ht₀ ht₁ hm hδ hW hx hx' (fun _ => ⟨Equiv.refl _,fun _ => ⟨rfl,rfl⟩⟩)
  have hc := route (ρ:=𝒗) (χ:=𝒌) (ν:=𝒍)
    hb hR hw hw' hθ he ht hl hl' h₀ h₁ hσ hσ' hw₀ hp hf
    (Tray.paths L).2.2.1 (Skein.last_path L) (Tray.paths L).2.2.2.1
    (by intro y; simp only [sumSq]; ring) (by intro y; simp only [Skein.last,Tray.kp,Tray.kq]; abel)
    hd hs hs' hh ht₀ ht₁ hm hδ hW hx hx' (by
      intro K
      refine ⟨(turn K).symm,fun y => ⟨rfl,?_⟩⟩
      change K-((K-(y.1+y.2))+y.1) = y.2
      abel)
  have hj := ((ha.add hb').add hc).mono (le_of_eq (by unfold cost;ring :
    2*(2*𝓊 + 2*𝓊)+2*𝓊 = cost C R δ w))
  unfold Skein.Wide table
  simpa only [←Complex.ofReal_add,←mul_add] using hj

end Hawthorn
end Moat
