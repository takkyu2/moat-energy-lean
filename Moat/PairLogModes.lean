module

public import Moat.PairLogIdentity
public import Moat.PairKernel

/-! # The kinetic pairing of the physical three-particle return
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}


open Moat.Spectral
variable {F : Site L → Site L → Site L → Wave (Site L)}

def legs (ψ : Wave (Site L)) (k l v : Site L) := mode v (mode l (mode k ψ))

theorem legs_rotate (ψ : Wave (Site L)) (k l v : Site L) :
    legs ψ l v k = legs ψ k l v := by
  unfold legs
  rw [mode_comm (mode l ψ) v k,mode_comm ψ l k]

def insert (l : Site L) := raise (fun x => conj (plane l x))

theorem insert_adj (l : Site L) (φ ψ : Wave (Site L)) :
    ⟪insert l φ,ψ⟫_ℂ = ⟪φ,mode l ψ⟫_ℂ := raise_adj _ _ _

def two (G : Site L → Site L → Site L → Wave (Site L)) (k : Site L) :=
  ∑ l, ∑ v, insert l (insert v (G k l v))

theorem two_adj (G : Site L → Site L → Site L → Wave (Site L)) (ψ : Wave (Site L)) :
    (∑ k, (⟪two G k,(g (momentum k) : ℂ) • mode k ψ⟫_ℂ).re) =
      pairing G (fun k l v => (g (momentum k) : ℂ) • legs ψ k l v) := by
  simp only [two,sum_inner,insert_adj,map_smul,Complex.re_sum,pairing,total,legs]

theorem realize (ψ : Wave (Site L)) (hσ : 0 < σ)
    (hF : ∀ k l v, F k l v ≠ 0 → σ^2 ≤ sumSq k l v) :
    𝑉 * (∑ k, (⟪two (coefficient σ F) k,(g (momentum k) : ℂ) • mode k ψ⟫_ℂ).re) =
      pairing F (legs ψ) := by
  rw [two_adj,return_exact (legs_rotate ψ) hF hσ]

end PairLog
end Moat
