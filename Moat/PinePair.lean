module

public import Moat.MeadowBalance
public import Moat.CedarFirst

/-! # Lipschitz continuity of a normalized pair measurement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pine
open Moat.Chords Moat.Shear Moat.Across Moat.Spectral Moat.Dual Moat.Record Moat.EdgeMask
variable {L N j n : ℕ} [NeZero L] {X : Finset (Site L)} {k : Site L}
    {T U : Tag L} {ψ : Wave (Site L)} {f g₀ : Site L → ℝ}
    {ν α μ t ε σ r s d ξ : ℝ}
local notation "𝑉" => volume L
local notation "𝚫" => (2*(n:ℝ)*μ)
local notation "𝑨" => (1024*10*10*𝚫/α)
local notation "𝑭" => Vane.far X n α (2*t)

theorem unit_area (hf : UnitMask f) : area f ≤ 𝑉 := by
  refine (sum_le_sum (s:=univ) (g:=fun _ => (1:ℝ)) (fun k _ => Stem.flat
    (Cedar.unit_abs hf k))).trans_eq ?_
  simp [volume,sq]

theorem change (hψ : State .hard N ψ) (hs : Solo T) (hg : UnitMask g₀)
    (hn : (N:ℝ) ≤ ν^2*𝑉) (hv : 0 < ν) (hu : ν ≤ 1) (he : 0 ≤ ε)
    (hf : ∀ k, |f k| ≤ ε) : |P ψ T f g₀| ≤ 2*ε*ν*𝑉 := by
  have hl := volume_pos L
  have hn' : (N:ℝ) ≤ 𝑉 := hn.trans
    (mul_le_of_le_one_left hl.le (pow_le_one₀ hv.le hu))
  have hx := mass_bound ψ f (S:=univ) (fun k hk => (hk (mem_univ k)).elim) hf
  rw [occ,mode_mass hψ] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg ε))
  have hz : 2*area g₀+Spectral.mass ψ g₀ ≤ 4*𝑉 := by
    linarith only [unit_area hg,hg.mass_le hψ,hn',hl]
  refine (P_bound hψ.unit hs _ _).trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  exact (mul_le_mul hy hz (by have := area_nonneg g₀;have := mass_nonneg ψ g₀;positivity)
    (by positivity)).trans_eq (by ring)

theorem compare (hψ : State .hard N ψ) (hs : Solo T) (hf : UnitMask f) (hg : UnitMask g₀)
    (hn : (N:ℝ) ≤ ν^2*𝑉) (hv : 0 < ν) (hu : ν ≤ 1) (he : 0 ≤ ε)
    (hx : ∀ k, |f k-g₀ k| ≤ ε) :
    |P ψ T f f-P ψ T g₀ g₀| ≤ 4*ε*ν*𝑉 := by
  have h₁ := change (f:=f-g₀) hψ hs hf hn hv hu he hx
  have h₂ := change (f:=f-g₀) hψ hs hg hn hv hu he hx
  rw [P_sub,P_swap ψ T g₀ f] at h₁
  rw [P_sub] at h₂
  exact (abs_sub_le _ (P ψ T f g₀) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Pine
end Moat
