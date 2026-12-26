module

public import Moat.KelpPacket

/-! # Counting the active centers across the orbit without a loss in the number of windows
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

variable {A : Family L} {G : Verbena.Index L → Site L → ℝ}
local notation "𝒀" => Skein.Index L
local notation "𝝨" => (fun x : 𝑿 => Ginkgo.square (last x) (second x) (third x) (fourth x))

def gate (A : Family L) (K m k u : 𝑲) : ℝ :=
  if ∃ j, A K k u (m,j) ≠ 0 then 1 else 0

def flare (A : Family L) (x : 𝑿) (m : 𝑲) :=
  Ginkgo.orbit (fun k u _ _ => gate A x.1 m k u) (last x) (second x) (third x) (fourth x)

def mass (σ : ℝ) (A : Family L) (x : 𝑿) (m : 𝑲) :=
  energy σ x * flare A x m

def Covers (b a : ℝ) := 0 ≤ b ∧ (a ≠ 0 → 1 ≤ b)

theorem Covers.add {b₁ b₂ a₁ a₂ : ℝ} (h : Covers b₁ a₁) (g : Covers b₂ a₂) :
    Covers (b₁+b₂) (a₁+a₂) := by
  refine ⟨add_nonneg h.1 g.1,fun he => ?_⟩
  by_cases ha : a₁ = 0
  · exact (g.2 (by simpa only [ha,zero_add] using he)).trans (le_add_of_nonneg_left h.1)
  exact (h.2 ha).trans (le_add_of_nonneg_right g.1)

theorem guard (A : Family L) (x : 𝑿) (m : 𝑲) (j : 𝑱) :
    Covers (flare A x m) (arrange A x (m,j)) := by
  have hg (k u : 𝑲) : Covers (gate A x.1 m k u) (A x.1 k u (m,j)) := by
    constructor
    · unfold gate;split <;> norm_num
    intro h
    rw [gate,ite_eq_left ⟨j,h⟩]
  have hi (k u l v : 𝑲) := ((hg k u).add (hg k l)).add (hg k v)
  exact (((hi (last x) (second x) (third x) (fourth x)).add
    (hi (second x) (third x) (fourth x) (last x))).add
    (hi (third x) (fourth x) (last x) (second x))).add
    (hi (fourth x) (last x) (second x) (third x))

theorem flare_pos (A : Family L) (x : 𝑿) (m : 𝑲) : 0 ≤ flare A x m := by
  have hg (k u : 𝑲) : 0 ≤ gate A x.1 m k u := by unfold gate;split <;> norm_num
  simp only [flare,Ginkgo.orbit,Ginkgo.turns,Ginkgo.inside]
  repeat' first | apply add_nonneg | apply hg

theorem mass_pos (h : 0 < σ) (A : Family L) (x : 𝑿) (m : 𝑲) : 0 ≤ mass σ A x m :=
  mul_nonneg (Ginkgo.prop_pos h ..).le (flare_pos A x m)

omit [NeZero L] in
theorem narrow (h : ∀ K k u i, A K k u i ≠ 0 → σ ≤ height u) (hσ : 0 < σ)
    (hx : (fun j => arrange A x (m,j)) ≠ 0) : σ^2 ≤ 𝝨 x := by
  by_contra hn
  apply hx
  funext j
  change Ginkgo.orbit (fun k u _ _ => A x.1 k u (m,j)) (last x) (second x) (third x) (fourth x) = 0
  apply Ginkgo.narrow _ hn
  intro k u l v hh
  have he := pow_le_pow_left₀ hσ.le (h x.1 k u (m,j) hh) 2
  unfold Ginkgo.square
  linarith only [he,sq_nonneg (height k),sq_nonneg (height l),sq_nonneg (height v)]

theorem count (h : ∀ K k u, (∑ m, gate A K m k u) ≤ B) (x : 𝑿) :
    ∑ m, flare A x m ≤ 12*B := by
  have hi (k u l v : 𝑲) :
      (∑ m, Ginkgo.inside (fun k u _ _ => gate A x.1 m k u) k u l v) ≤ 3*B := by
    simp only [Ginkgo.inside,sum_add_distrib]
    linarith only [h x.1 k u,h x.1 k l,h x.1 k v]
  simp only [flare,Ginkgo.orbit,Ginkgo.turns,sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add (hi ..) (hi ..)) (hi ..)) (hi ..)).trans_eq (by ring)

end Kelp
end Moat
