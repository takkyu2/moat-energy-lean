module

public import Moat.KelpShift
public import Moat.KelpPath
public import Moat.GinkgoProp
public import Moat.VerbenaRender

/-! # Ordered external legs at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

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

def scale (a : ℝ) (W : Finset 𝑲) := -1/(8*a*Dill.total W)

def packet (a : ℝ) (μ : 𝑲 → ℝ) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (H : 𝑱 → 𝑲 → ℝ) (K k u : 𝑲) (i : 𝑨) :=
  scale a W * (F i.1 k u * Linen.shift μ H i.2 (K-k))

abbrev Family (L : ℕ) := Site L → Site L → Site L → Site L × Axial.Label L → ℝ

def arrange (A : Family L) (x : 𝑿) :=
  Ginkgo.orbit (fun k u _ _ => A x.1 k u) (last x) (second x) (third x) (fourth x)

def energy (σ : ℝ) (x : 𝑿) :=
  Ginkgo.prop σ (last x) (second x) (third x) (fourth x)

def symbol (σ : ℝ) (A : Family L) (x : 𝑿) (i : 𝑨) : ℝ :=
  g (momentum (last x))/(3*(L:ℝ)*𝑽)*energy σ x*arrange A x i

def table (σ : ℝ) (A : Family L) : Verbena.Symbol L 𝑨 :=
  fun x i => (symbol σ A x i:ℂ)

theorem dot (h : K = k+u+(l+v)) :
    ∑ i, (packet a μ W F H K k u i:ℂ) • fourier (fun z => Q z i) K =
      Ginkgo.send (fun _ _ => 1) (Fennel.output a μ W F H Q) k u l v := by
  rw [Fintype.sum_prod_type (α₁:=𝑲),Ginkgo.send,Complex.ofReal_one,one_smul,
    Fennel.output,Linen.output,←h,show l+v+u=K-k by rw [h];abel]
  refine sum_congr rfl fun m _ => ?_
  rw [Linen.combine,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [packet,scale,Fennel.coeff,←Complex.ofReal_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Kelp
end Moat
