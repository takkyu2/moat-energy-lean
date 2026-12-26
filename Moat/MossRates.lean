module

public import Moat.MossTrace

/-! # Bounds for the quartic part expressed entirely in momentum space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

open Moat.Duet
variable {Q : Site B} {f : Site B → ℝ} {U : Kernel B} {D G H J : ℝ}
local notation "𝑻" => (three Q U)
local notation "𝒛" => (tone Q t)
local notation "𝑨" => (Sprig.four 𝒛 (cut B N) 𝑻)

def mass4 (U : Kernel B) (t : ℝ) (N : ℕ) := 312*t^2*cost N*Duet.second U

def loss4 (U : Kernel B) (t : ℝ) (N : ℕ) :=
  144*t^2*cost N*(4*first (absolute U))/2 + 2*t^2*mass4 U t N/3

def motion4 (Q : Site B) (U : Kernel B) (t : ℝ) (N : ℕ) :=
  toll t (priceStep N) (Duet.second U) (cost N) (Duet.second (lift Q U))

theorem rates (h : Axis Q) (hu : Full Q U) (ht : 0 ≤ t) (hN : 0 < N) (x : Site B) :
    cube (𝑨 x) ≤ mass4 U t N ∧
    square (𝑨 x x + (2*𝒛 x) • 𝑻 x)/2 + 2*t^2*cube (𝑨 x)/3 ≤ loss4 U t N ∧
    cube (stencil 𝑨 x) ≤ motion4 Q U t N ∧
    cube (stencil (stencil 𝑨) x) ≤ 24*motion4 Q U t N := by
  have hm := tone_norm h ht
  have hf := Moss.sym B N
  have hw := size (B:=B) hN
  have hu₀ := three_sym hu
  have hs := fun j => (three_weight h U j).le
  have he (i : Site B) : square (stencil 𝑻 i) ≤ Duet.second (lift Q U) := by
    rw [three_stencil,three_weight h]
  have h₀ := Sprig.size hm hf hw hu₀ hs x
  have h₁ := Sprig.contact hm hf (start hN) hw hu₀ (pinned h U) x
  unfold loss4 mass4
  exact ⟨h₀,add_le_add (by gcongr) (by gcongr),
    move hm (tone_zero h t x) hf hw (gradient hN x) hu₀ hs (he x),
    twice hm (tone_zero h t) hf hw (gradient hN) hu₀ hs he x⟩

end Moss
end Moat
