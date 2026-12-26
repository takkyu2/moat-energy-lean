module

public import Moat.FringeIdentity

/-! # Total high-window error for kernels with zero contact
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


open Moat.Belt

theorem four {b₁ b₂ b₃ b₄ y : ℝ} (h : y+2*b₁+2*b₂+b₃+b₄ = 0) :
    y^2 ≤ 16*(b₁^2+b₂^2+b₃^2+b₄^2) := by
  rw [show y = -(2*b₁+2*b₂+b₃+b₄) by linarith only [h]]
  linarith only [sq_nonneg (2*b₁-2*b₂),sq_nonneg (b₃-b₄),
    sq_nonneg (2*b₁+2*b₂-(b₃+b₄)),sq_nonneg b₃,sq_nonneg b₄]

def price (N : ℕ) (ε β ρ : ℝ) := 16*(9*(N/ρ) + 9*((1+ε)/ε) + 72/β^2)

theorem remainder (h : estimate ψ a C K) (hC : 0 ≤ C)
    (hs : Spectral.Symmetric K) (h0 : bill K (fun _ _ => 1) = 0)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hδ : 8*δ ≤ β) (hN : 1 ≤ Belt.pay ε δ N)
    (hρ : 1 ≤ ρ) (ha : 0 < a) (ha' : a*ρ ≤ δ) :
    let m := center (L:=L) N ε δ β
    (bill K (rank m m) + bill K (mask N ε δ β ρ)) ^ 2 ≤
      price N ε β ρ * C * kinetic ψ := by
  intro m
  have hu := (le_mul_of_one_le_right ha.le hρ).trans ha'
  have hc (k : Site L) := cut_bounds he hd hd' N β k
  have h₁ := ratio h hC he he' hd hd' hρ ha' N β
  have h₂ := cross h hC he he' hd hd' hu (fun q => (hc q).1)
    (fun _ => inside he he' hd hd' hβ' hδ hN) N β
  have hh : ∀ g : Site L → ℝ, (∀ q, 0 ≤ g q ∧ g q ≤ 1) →
      bill K (rank (outer N ε δ β) g) ^ 2 ≤ 36*C/β^2 * kinetic ψ :=
    fun _ => Fringe.high h hC (by linarith only [hu,hd'] : a ≤ 3) hβ (fun k => (hc k).2)
    (fun k h => le_of_not_gt fun he => h (ite_eq_left he))
  have h₃ := hh (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have h₄ := hh (fun k => 1-outer N ε δ β k)
    (fun k => by constructor <;> linarith only [(hc k).2])
  refine (four ((identity hs he hd hρ N β).trans h0)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add h₁ h₂) h₃) h₄) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
  rw [price]
  ring

end Fringe
end Moat
