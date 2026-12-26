module

public import Moat.FennelMatrix
public import Moat.FennelSum

/-! # Rescaled fiber matrices implement the physical three-body denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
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

local notation "𝓜" => (prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.PairLog
local notation "𝒜" => (1/(2*C))
local notation "𝒫" => (Dahlia.price (1/(2*C)))
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)

local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝒵" => (Dill.total W)
local notation "𝑮" => (√(propagator σ k u v))
local notation "𝒉" => (√(Dahlia.density w z))

local notation "𝒓" => (9*C)
local notation "𝒃" => (overhead C δ (penalty C R))
local notation "𝖚" => (quota (9*C) (overhead C δ (penalty C R)))

local notation "𝑨" => (matrix S b θ o w σ μ W F K)
local notation "𝑻" => (prune S b θ o T)

theorem dot (hw : 0 < w) (he : K = k+u+v) :
    ∑ i, 𝑨 (k,u) i • pack w T K i =
      (𝑮:ℂ) • pass μ W F 𝑻 k u v := by
  rw [Fintype.sum_prod_type (α₁:=𝑲),sum_comm,pass,smul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_sum,smul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hp : (√(Dahlia.density w z):ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (Dahlia.density_pos hw z)).ne'
  simp only [matrix,pack,he,add_sub_cancel_left,prune]
  split
  · rw [smul_smul,smul_smul,smul_smul]
    congr 1
    push_cast
    rw [div_mul_cancel₀ _ hp,mul_assoc]
  rw [zero_smul,smul_zero,smul_zero,smul_zero]

theorem apply_bound (hw : 0 < w)
    (hh : ∀ K, Chive.Bound (matrix S b θ o w σ μ W F K) H) (T : 𝑲 → 𝑲 → 𝑲 → E) :
    bill σ (pass μ W F (prune S b θ o T)) ≤ H * mass w T := by
  rw [bill_sum,mass_sum hw,mul_sum]
  refine sum_le_sum fun K _ => le_trans (le_of_eq ?_) ((hh K).2 E (pack w T K))
  refine sum_congr rfl ?_
  rintro ⟨k,u⟩ _
  rw [dot hw (show K = k+u+(K-(k+u)) by abel)]

theorem control (hC : 1 ≤ C) (hR : 2*C ≤ R) (hw : 0 < w)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hd : d ≤ e^2) (hd' : d ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hx : 2*(9*C*w) ≤ 1/2) (hl : 1 ≤ 9*C*w*L) (hδ : 0 < δ)
    (hW : Frame (δ*w) 𝒬) (hμ : Law w μ)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hc : ∀ m k u, |F m k u| ≤ C) (σ : ℝ)
    (T : 𝑲 → 𝑲 → 𝑲 → E) :
    bill σ (pass μ 𝒬 F (prune 𝑺 𝑩 θ o T)) ≤ 𝖚*w*𝑽^2*mass w T :=
  apply_bound hw (matrix_bound hC hR hw hθ he ht hd hd' h₀ h₁ hx hl hδ hW hμ hf hc σ) T

end Fennel
end Moat
