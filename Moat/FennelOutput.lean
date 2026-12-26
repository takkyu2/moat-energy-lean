module

public import Moat.FennelPass

/-! # The actual four-body input and its factor and sign after transfer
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

open Moat.Mirror
variable {I : Type} [Fintype I] {i : I}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑷" => Aster.window Z b θ o
variable {Q : Site L → Site L × Axial.Label L → Wave (Space I (Site L))}
local notation "𝑼" => (fun x m j => Q x (m,j))
local notation "𝒇" => (Rowan.low S)

def coeff (a : ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (k u m : 𝑲) : ℂ :=
  ((-(F m k u/Dill.total W)/(8*a):ℝ):ℂ)

def output (a : ℝ) (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (P : 𝑱 → 𝑲 → ℝ) (Q : 𝑲 → 𝑲 × 𝑱 → E) :=
  Linen.output μ P (coeff a W F) (fun x m j => Q x (m,j))

def signal (r : ℝ) (i : I) (S Z : Finset 𝑲) (b θ : ℝ) (o : Bool)
    (Q : 𝑲 → 𝑲 × 𝑱 → 𝑿) (z K m : 𝑲) :=
  fourier (Linen.returned r i (Rowan.low S) (Aster.window Z b θ o)
    (fun x j => Q x (m,j)) z) K

theorem silent (hz : ¬nearby S b θ o z) :
    signal r i S Z b θ o Q z K m = 0 := by
  have he : Linen.take 𝒇 𝑷 z = 0 :=
    Dahlia.silent (fun h => hz (.inl h)) Z
  rw [signal]
  simp [Linen.returned,he,Receiver.port,privateMode,Color.paint,packet,raise_apply,fourier]

theorem pruned :
    prune S b θ o (signal r i S Z b θ o Q) = signal r i S Z b θ o Q := by
  funext z K m
  unfold prune
  split
  · rfl
  exact (silent (by assumption)).symm

theorem transport (r a : ℝ) (i : I) (S Z : Finset 𝑲) (b θ : ℝ) (o : Bool)
    (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (Q : 𝑲 → 𝑲 × 𝑱 → 𝑿) (k u v : 𝑲) :
    Ginkgo.transport r i (Rowan.low S) (output a μ W F (Aster.window Z b θ o) Q) k u v =
      (-((4*a:ℝ):ℂ)⁻¹) • pass μ W F (signal r i S Z b θ o Q) k u v := by
  rw [output,Linen.move,Linen.image,pass,smul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [smul_sum,smul_smul]
  refine sum_congr rfl fun z _ => ?_
  unfold signal
  congr 1
  unfold coeff
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Fennel
end Moat
