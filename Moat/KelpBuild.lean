module

public import Moat.KelpPacket

/-! # The quartet input realizes all twelve ordered placements with the physical coefficient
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

local notation "𝓦₀" => packet a μ W F H
local notation "𝑻" => Ginkgo.send (fun _ _ => 1) (Fennel.output a μ W F H Q)
local notation "𝑪" => (fun i => fourier (fun z => Q z i) K)
variable {A : Family L}

theorem inside (h : K = k+u+(l+v)) :
    ∑ i, (Ginkgo.inside (fun k u _ _ => 𝓦₀ K k u) k u l v i:ℂ) • 𝑪 i =
      Ginkgo.inside 𝑻 k u l v := by
  simp only [Ginkgo.inside,Pi.add_apply,Complex.ofReal_add, add_smul, sum_add_distrib]
  rw [dot h,dot (show K=k+l+(v+u) by rw [h];abel),
    dot (show K=k+v+(u+l) by rw [h];abel)]

theorem cyclic (h : K = k+u+(l+v)) :
    ∑ i, (Ginkgo.orbit (fun k u _ _ => 𝓦₀ K k u) k u l v i:ℂ) • 𝑪 i =
      Ginkgo.orbit 𝑻 k u l v := by
  simp only [Ginkgo.orbit,Ginkgo.turns,Pi.add_apply,Complex.ofReal_add,
    add_smul, sum_add_distrib]
  rw [inside h,inside (show K=u+l+(v+k) by rw [h];abel),
    inside (show K=l+v+(k+u) by rw [h];abel), inside (show K=v+k+(u+l) by rw [h];abel)]

theorem build :
    Verbena.build (table σ 𝓦₀) Q = Verbena.bulk (Ginkgo.coeff σ 𝑻) := by
  funext x
  have he : x.1 = last x + second x + (third x + fourth x) := by
    unfold last second third fourth
    abel
  simp only [Verbena.build,table,symbol,Complex.ofReal_mul,←smul_smul,←smul_sum,arrange]
  rw [cyclic he]
  simp only [Verbena.bulk,Ginkgo.coeff,last,second,third,fourth,energy,Complex.ofReal_mul,
    ←smul_smul]

end Kelp
end Moat
