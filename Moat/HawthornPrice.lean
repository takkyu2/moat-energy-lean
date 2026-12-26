module

public import Moat.HawthornTray

/-! # Price per displaced packet in the differentiated trimer matrix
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

def gain (C R δ : ℝ) :=
  Tray.premium 8*4^8*4^12 * Fennel.overhead C δ (3*Fennel.penalty C R)

theorem gain_pos (C R δ : ℝ) : 0 ≤ gain C R δ := by
  have hp := Tray.premium_pos 8
  exact mul_nonneg (by positivity) (Fennel.overhead_pos (by unfold Fennel.penalty;positivity))

theorem rescale (hw : 0 < w) (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hp : 𝑷 x ≤ 3*𝒢*𝑽*𝛎 z) (hC : 0 ≤ C) :
    Tray.premium 8*𝖂/𝑽^2 * 𝑷 x ≤ Fennel.cap L w (gain C R δ / 𝑽^2) := by
  have hv := volume_pos L
  have hz := Dahlia.density_pos hw z
  have h₀ := Lime.prop_pos σ (last x) (Tray.kp x) (Tray.kq x)
  have h₁ : (√(𝑷 x))^2 ≤ 3*𝒢*𝑽*𝒉^2 := by rw [sq_sqrt h₀,sq_sqrt hz.le]; exact hp
  have hi := Fennel.rescale hw hδ hv (sqrt_pos.mpr hz) (Dill.total_sq hW) h₁
    (le_of_eq (abs_of_nonneg hC)) (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ 𝜆)))
  have he := Tray.premium_pos 8
  have hh := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ Tray.premium 8*4^8*4^12/𝑽^2)
  rw [div_pow,mul_pow,mul_pow,sq_sqrt h₀] at hh
  exact le_trans (le_of_eq (by
    simp only [div_eq_mul_inv,mul_pow,inv_pow]
    ring : Tray.premium 8*𝖂/𝑽^2 * 𝑷 x =
      Tray.premium 8*4^8*4^12/𝑽^2 * (𝑷 x*(C/𝒵)^2*𝜆^2/𝒉^2))) (hh.trans_eq (by
        unfold Fennel.cap gain;ring))

end Hawthorn
end Moat
