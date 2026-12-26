module

public import Moat.CuminIdeal
public import Moat.CuminMeasure

/-! # Replacing the narrow-frame model in the full inverse-dispersion norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cumin
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o i : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

local notation "𝓜" => (Fennel.prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.Fennel Moat.PairLog
variable {s : ℝ} {U V : Site L → Site L → Site L → E}
local notation "𝑱₀" => (24*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))
local notation "𝑽₀" => (2*C*w)

local notation "𝛥" => (2*(n:ℝ)*r)
local notation "𝜀" => (C*(12*(4*𝛥+28*(δ*w))/w))
local notation "𝖒" => (Fennel.model W 𝓓 Y)

local notation "𝖎" => (ideal w β o Y)

theorem replace (hL : 4 ∣ L) (hs : Ribbon.Scale x L α B w) (h : Dill.Tame C β)
    (hx : 4*x^350 ≤ 1/8) (hw : C*w ≤ 1/16) (hθ : θ ≤ x^360)
    (hz : ∀ K, fourier Y K ≠ 0 → height K ≤ τ*w ∧ jac o K ≤ θ/2)
    (hδ : 14*(δ*w) ≤ θ/2) (ht : τ*w+14*(δ*w) ≤ w/(16*C))
    (hW : Frame (δ*w) W) (hX : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (he : 4*𝛥 + 28*(δ*w) ≤ 1/16)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (hd : δ ≤ 1)
    (hc : C ≤ 1/x) (hr' : 9*(C*w) ≤ θ)
    (hh' : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hd' : 𝛥 ≤ w/(16*C)) (σ : ℝ) :
    Fennel.bill σ (𝖒-𝖎) ≤ constant C*w*𝑽^2*𝜀^2 * ∑ K, ‖fourier Y K‖^2 := by
  exact measure h.pos hs.width hh hl (fun _ _ _ =>
    support h hs.width hW hd (fun _ _ _ =>
      Dill.zone hL hs h hc (by linarith only [hw]) hθ hr' hh' hr hd'))
    (point hL hs h hx hw hθ hz hδ ht hW hX hr he) σ

theorem combine (h₁ : Fennel.bill σ (U-V) ≤ H) (h₂ : Fennel.bill σ (V-T) ≤ B) :
    Fennel.bill σ (U-T) ≤ 2*H+2*B := by
  rw [←sub_add_sub_cancel U V T]
  exact (Fennel.split ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ zero_le_two) (mul_le_mul_of_nonneg_left h₂ zero_le_two))

end Cumin
end Moat
