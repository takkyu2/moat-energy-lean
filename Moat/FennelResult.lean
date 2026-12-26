module

public import Moat.FennelOutput
public import Moat.FennelApply

/-! # Weighted transfer of the physical response before replacing its narrow-frame average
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
open Moat.Mirror
variable {I : Type} [Fintype I] {i : I}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑷" => Aster.window Z b θ o
variable {Q : Site L → Site L × Axial.Label L → Wave (Space I (Site L))}
local notation "𝑼" => (fun x m j => Q x (m,j))
local notation "𝒇" => (Rowan.low S)

local notation "𝒫₀" => Aster.window Z 𝑩 θ o
local notation "𝓡" => signal r i 𝑺 Z 𝑩 θ o Q
local notation "𝕐" => Wave (Space I (Site L))
variable {Y₀ : Site L → Wave (Space I (Site L))}
local notation "𝓖" => Dahlia.model 𝑩 h o 𝒬 Y₀
local notation "𝔅" => output a μ 𝒬 F 𝒫₀ Q
local notation "𝖆" => ((4*a:ℝ):ℂ)

def model (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (Y : 𝑲 → E) (k u v : 𝑲) :=
  (mean W F (k+u+v) k u:ℂ) • fourier Y (k+u+v)

omit [InnerProductSpace ℂ E] in
theorem prune_sub (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (T U : 𝑲 → 𝑲 → 𝑲 → E) :
    prune S b θ o (T-U) = prune S b θ o T - prune S b θ o U := by
  funext z K m
  simp only [prune,Pi.sub_apply]
  split <;> simp

theorem result (hC : 1 ≤ C) (hR : 2*C ≤ R) (hw : 0 < w)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hd : d ≤ e^2) (hd' : d ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hx : 2*(9*C*w) ≤ 1/2) (hl : 1 ≤ 9*C*w*L) (hδ : 0 < δ)
    (hW : Frame (δ*w) 𝒬) (hμ : Law w μ)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hc : ∀ m k u, |F m k u| ≤ C)
    (hb : w + 2*(9*(C*w)+14*(δ*w)) ≤ 𝑩) (hh : 𝑩 ≤ h)
    (ha : 0 < a) (σ : ℝ) :
    bill σ ((-𝖆) • Ginkgo.transport r i (Rowan.low 𝑺) 𝔅 - model 𝒬 F Y₀)
      ≤ 𝖚*w*𝑽^2*mass w (𝓡-𝓖) := by
  have hr : 0 < R := by linarith only [hC,hR]
  have hn : 𝖆 ≠ 0 := by exact_mod_cast (by positivity : 4*a ≠ 0)
  have hh' : model 𝒬 F Y₀ = pass μ 𝒬 F (prune 𝑺 𝑩 θ o 𝓖) := by
    funext k u v
    exact (on_model hμ hW hb (by positivity) hh (fun m => hf m k u)).symm
  have ht' : (-𝖆) • Ginkgo.transport r i (Rowan.low 𝑺) 𝔅 = pass μ 𝒬 F 𝓡 := by
    funext k u v
    simp only [Pi.smul_apply,transport,smul_smul,neg_mul_neg,mul_inv_cancel₀ hn,one_smul]
  have h' := control hC hR hw hθ he ht hd hd' h₀ h₁ hx hl hδ hW hμ hf hc σ (𝓡-𝓖)
  rw [prune_sub,pruned,subtract] at h'
  rw [hh',ht']
  exact h'

end Fennel
end Moat
