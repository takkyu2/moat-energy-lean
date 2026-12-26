module

public import Moat.MarigoldLead
public import Moat.MarigoldCount

/-! # The density scale of the quartet operator norm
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

def factor (C p : ℝ) :=
  9^24*12^2*3*Tray.premium 12*220*(4^12*(4^12*C^2))/9 *
    (36*(2*(10*C))^2)^2*(8*(10*C))*fee C p

def cost (C p δ : ℝ) := factor C p*16/δ^2

theorem factor_pos (hc : 0 ≤ C) (p : ℝ) : 0 ≤ factor C p := by
  have := Tray.premium_pos 12
  unfold factor fee
  positivity

theorem scale (hw : 0 < w) (ha : 0 < a) (hd : 0 < δ) (hW : Frame (δ*w) 𝒬) :
    (Kelp.scale a 𝒬)^2 ≤ 16/(a^2*(δ*w)^2*𝑽) := by
  have ht := Dill.total_pos hW
  have hv := volume_pos L
  have hh := Dill.total_sq hW
  unfold Kelp.scale
  rw [div_pow]
  field_simp
  linarith only [hh]

theorem price (hw : 0 < w) (ha : 0 < a) (hd : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hc : 0 ≤ C) (he : w^2*y^2 = a) :
    Kelp.price L 12 𝕯 𝖉 𝖒 ≤ cost C p₀ δ*(w/a) := by
  have hv := volume_pos L
  have hp := factor_pos hc p₀
  have hr := scale hw ha hd hW
  have h₁ := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ factor C p₀*𝑽*w^5*y^2)
  refine le_trans (le_of_eq ?_) (h₁.trans_eq ?_)
  · unfold Kelp.price Kelp.charge factor volume
    field_simp
    ring
  unfold cost
  field_simp
  rw [←he]
  ring

end Marigold
end Moat
