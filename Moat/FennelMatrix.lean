module

public import Moat.FennelPrice
public import Moat.FennelCap
public import Moat.FennelPass

/-! # A displacement matrix acting between Hilbert spaces on a common momentum fiber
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

def matrix (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (w σ : ℝ)
    (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (K : 𝑲) (y i : 𝑲 × 𝑲) : ℂ :=
  let k := y.1
  let u := y.2
  let v := K-(k+u)
  if nearby S b θ o i.1 then
    ((√(propagator σ k u v)*(F i.2 k u / Dill.total W)*μ (u+v-i.1)/
      √(Dahlia.density w i.1) : ℝ):ℂ)
  else 0

theorem matrix_bound (hC : 1 ≤ C) (hR : 2*C ≤ R) (hw : 0 < w)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hd : d ≤ e^2) (hd' : d ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hx : 2*(9*C*w) ≤ 1/2) (hl : 1 ≤ 9*C*w*L) (hδ : 0 < δ)
    (hW : Frame (δ*w) 𝒬) (hμ : Law w μ)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hc : ∀ m k u, |F m k u| ≤ C) (σ : ℝ) (K : 𝑲) :
    Chive.Bound (matrix 𝑺 𝑩 θ o w σ μ 𝒬 F K) (𝖚*w*𝑽^2) := by
  have hC' := zero_lt_one.trans_le hC
  refine fiber (K:=K) hw (by positivity) hx hl (overhead_pos (by unfold penalty;positivity))
    (fun k u z m hh => ?_)
  let v := K-(k+u)
  simp only [matrix] at hh ⊢
  split at hh
  next hz =>
    rw [ite_eq_left hz]
    have hf' : F m k u ≠ 0 := by
      intro h
      exact hh (by simp [h])
    have hm : μ (u+v-z) ≠ 0 := by
      intro h
      exact hh (by simp [show μ (u+(K-(k+u))-z) = 0 from h])
    have hz' := shift hμ hm
    have h := hf m k u hf'
    have hh' : gap z (K-k) ≤ w := by
      rw [show K-k=u+v by dsimp [v];abel]
      exact hz'
    refine ⟨by linarith only [h.near],?_,?_,
      entry hw hδ hW (forced hC hR hw hθ he ht hd hd' h₀ h₁ h hz hz' σ) hμ (hc m k u)⟩
    · linarith only [hh',le_mul_of_one_le_left hw.le hC,hw]
    linarith only [h.top,mul_pos hC' hw]
  contradiction

end Fennel
end Moat
