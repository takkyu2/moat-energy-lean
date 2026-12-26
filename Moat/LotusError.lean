module

public import Moat.LotusNorm
public import Moat.LotusSparse

/-! # The sparse estimate on the full recombined error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

variable {Q : Site L → Site L × Axial.Label L → E}
    {T : Site L → Site L → E}
local notation "𝛾" => ((-(8*a)*√a:ℝ):ℂ)
local notation "𝖋" => (fun m => 𝛾 * Fennel.coeff a W F k u m)
local notation "𝑷" => (Aster.window Z b θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

open Moat.Fennel
local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝒜" => (9*C*w)
local notation "𝔓" => (144*(9*C)^2)
local notation "𝓗" => (1024*C^2/δ^2)
local notation "𝓒" => (𝓗/(w^2*𝑽))

theorem error (hc : 0 < C) (hw : 0 < w) (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (ht : 2*𝒜 ≤ 1/2) (hl : 1 ≤ 𝒜*L)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hh : ∀ m k u, |F m k u| ≤ C) (T G : 𝑲 → 𝑲 → E) :
    mass (extract 𝒬 F T-extract 𝒬 F G) ≤
      price C δ * w^3 * 𝑽^2 * ∑ K, ∑ m, ‖T K m-G K m‖^2 := by
  rw [sum,mul_sum]
  refine sum_le_sum fun K _ => ?_
  have h := (bound hc hw hδ hW ht hl hf hh).2 E (fun m => T K m-G K m)
  rw [Fintype.sum_prod_type (α₁:=𝑲)] at h
  simpa only [matrix,extract,Pi.sub_apply,smul_sub,sum_sub_distrib] using h

end Lotus
end Moat
