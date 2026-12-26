module

public import Moat.HawthornPacket
public import Moat.HawthornPrice

/-! # Support and displacement bounds for all eighth differences of a trimer row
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

theorem cut (hw₀ : σ ≤ w/(2*C)) (hσ : 0 < σ)
    (hf : ∀ m k u, 𝒟 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hw : 0 < w) (hw' : w ≤ 1) (hE : ∀ y, 𝑺₀ y = sumSq (ρ y) (χ y) (ν y))
    (hh : 𝖕 y ≠ 0) :
    σ^2 ≤ 𝑺₀ y := by
  have h := (live hf hw hw' hh).2.1
  rw [hE]
  unfold sumSq
  exact (pow_le_pow_left₀ hσ.le (hw₀.trans h.base) 2).trans (by
    linarith only [sq_nonneg (height (ρ y)),sq_nonneg (height (ν y))])

theorem spread (hb : Dill.Tame C β) (hR : 2*C ≤ R) (hw : 0 < w) (hw' : w ≤ 1)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hl : h ≤ e^2) (hl' : h ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hσ : 0 < σ) (hσ' : σ ≤ w) (hw₀ : σ ≤ w/(2*C)) (hp : 32*8*step L ≤ σ)
    (hf : ∀ m k u, 𝒟 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hρ : 𝒑 ρ) (hχ : 𝒑 χ) (hν : 𝒑 (fun y => χ y+ν y))
    (hE : ∀ y, 𝑺₀ y = sumSq (ρ y) (χ y) (ν y)) (hT : ∀ y, y.1 = ρ y + (χ y+ν y))
    (hy : Reach Step 8 x y) (hh : 𝖕 y ≠ 0) :
    𝓩 z ∧ gap (ρ x) m ≤ 𝓡*w ∧ gap z (x.1-ρ x) ≤ 𝓡*w ∧
      height (χ x) ≤ 𝓡*w ∧ 𝑷 x ≤ 3*𝒢*𝑽*𝛎 z := by
  obtain ⟨hz,hf₁,hz₁⟩ := live hf hw hw' hh
  have h₁' := Saffron.spread hρ hy
  have h₂' := Saffron.spread hν hy
  have h₃' := (shell_move hχ hy).1
  push_cast at h₁' h₂' h₃'
  have ht₀ := step_pos L
  have hw₁ := le_mul_of_one_le_left hw.le hb.one
  refine ⟨hz,?_,?_,?_,?_⟩
  · linarith only [h₁',hp,hσ',hw₁,hf₁.near,gap_tri (ρ x) (ρ y) m,ht₀]
  · rw [hT x,add_sub_cancel_left]
    change gap (χ x+ν x) (χ y+ν y) ≤ _ at h₂'
    linarith only [h₂',hp,hσ',hw₁,hw,hz₁,gap_tri z (χ y+ν y) (χ x+ν x),
      gap_comm (χ x+ν x) (χ y+ν y),ht₀]
  · linarith only [h₃',hp,hσ',hw₁,hw,hf₁.top,ht₀]
  have hq := prop (by simpa using hp : 32*((8:ℕ):ℝ)*step L ≤ σ) hy
    (cut hw₀ hσ hf hw hw' hE hh) hσ
  have hi : 𝑷 y = propagator σ (ρ y) (χ y) (ν y) := by
    dsimp only [propagator]
    have := hE y
    dsimp only at this
    rw [this]
  rw [hi] at hq
  exact hq.trans ((mul_le_mul_of_nonneg_left (Fennel.forced hb.one hR hw hθ he ht hl hl' h₀ h₁
    hf₁ hz hz₁ σ) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

end Hawthorn
end Moat
