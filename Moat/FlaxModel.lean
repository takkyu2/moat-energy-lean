module

public import Moat.LoamResult
public import Moat.WrenCompact

/-! # The compact reference source at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)

def model (p w n : ℝ) (Y : Bool → Site L → E) (P v : Site L) :=
  if Loam.cut p w v then ((4*n:ℝ):ℂ)⁻¹ • Lagoon.combine (fun o => target w o v) Y (P+v)
  else 0

local notation "𝑹" => model p w n Y

theorem live (hv : 𝑹 P v ≠ 0) : 𝑶 v ∧ ∃ o, fourier (Y o) (P+v) ≠ 0 := by
  by_cases h : Loam.cut p w v
  · refine ⟨h,?_⟩
    by_contra! hh
    exact hv (by simp [model,h,Lagoon.combine,hh])
  exact (hv (by simp [model,h])).elim

theorem scaled (hn : 0 < n) (hv : 𝑶 v) (Y : Bool → Site L → E) (ζ : Site L) :
    ((4*n:ℝ):ℂ) • model p w n Y (ζ-v) v =
      Lagoon.combine (fun o => target w o v) Y ζ := by
  rw [model,ite_eq_left hv,sub_add_cancel,smul_inv_smul₀ (by exact_mod_cast
    (by positivity : (4*n:ℝ) ≠ 0))]

omit [NeZero L] in
theorem response (hp : 0 < p) (hv : 𝑶 v) (o : Bool) : |target w o v| ≤ 1 := by
  have h₀ := (show 0 < p^6 by positivity).trans_le (hv.1.1 o)
  rw [center,abs_of_pos (Contour.radial_pos (by positivity) _)]
  exact Contour.radial_le_one (by positivity) _

theorem bounded (hp : 0 < p) (hv : 𝑶 v) (Y : Bool → Site L → E) :
    ∑ ζ, ‖Lagoon.combine (fun o => target w o v) Y ζ‖^2 ≤
      2*(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2) := by
  rw [sum_comm (f:=fun o ζ => ‖fourier (Y o) ζ‖^2),mul_sum]
  refine sum_le_sum fun ζ _ => (Lagoon.dual (fun o => target w o v)
    (fun o => fourier (Y o) ζ)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have hh (o : Bool) := pow_le_pow_left₀ (abs_nonneg _) (response hp hv o) 2
  simpa using sum_le_sum (s:=univ) (fun o _ => hh o)

end Flax
end Moat
