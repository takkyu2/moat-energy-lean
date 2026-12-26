module

public import Moat.ConduitIdentity

/-! # Common constants for the tip and remote masks
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

variable {x z a h E M P G : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {I K H : Type} [Fintype I] [Nonempty I] [Fintype K] [Fintype H]
    {T U : Bool → Mirror.Test I L} {V : Site L → Bool × K → Op I (Site L)}
    {σ f g : Site L → ℝ} {S : Bool → Site L → ℝ}
open Moat.Dual Moat.Axial Moat.Localized
variable {Z Y W : Finset (Site L)} {θ u w s a₀ : ℝ} {χ μ : Site L → ℝ}
    {P : Bool → K → Site L → ℝ} {V' : Site L → Bool × K → Op I (Site L)}
    {M M' : Site L → Bool × Label L → Op I (Site L)}


def frameBudget := max Axial.price (Sill.envelope EdgeMask.expense)

theorem budget_pos : 0 < frameBudget := Axial.cost_pos.trans_le (le_max_left ..)

omit [NeZero L] in
theorem budget {X Q : ℝ} {F : J → Site L → ℝ} (hF : Packet d s X Q A F) (hA : A ≤ B) :
    Packet d s X Q B F :=
  { hF with cost := hF.cost.trans hA }

theorem near_field (p : Zone x z) (hr : 1 < r) (hz : Sieve.Bounded σ)
    (hi : ∀ o y, idle r (U o y)) (hu : ∀ o y v, ‖U o y v‖ ≤ a*‖v‖)
    (hδ : 0 < δ) (hδ' : δ*Ascent.width x z ≤ 1/20)
    (hC : 0 < C) (hc : b ≤ C^2) (hb : 0 ≤ b) (ha : 0 < a) (hh : 0 < h)
    (hS : ∀ o k, |S o k| ≤ C/Ascent.width x z)
    (hw : ∀ o, area (S o) ≤ b*volume L/Ascent.width x z)
    (hf : Across.UnitMask f) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (hk : kinetic ψ ≤ h^2*(x^10/z^2)*volume L)
    (he : Ray.factor Bool (4000000*a) C δ*x*z^3 ≤ a^2)
    (hsmall : (4*r*b+1)*h*a ≤ t) :
    |Sieve.near σ r (Ray.offset L δ x z) (fun k => Tariff.band k*f k) f S U ψ| ≤
      t*x^4*volume L := by
  have hg (k : Site L) : |Tariff.band k*f k| ≤ height k := by
    rw [abs_mul,abs_of_nonneg (hf k).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf k).2
  exact (Beacon.near_le p hr hz hi hu hδ hδ' hC hc hb ha hh hS hw hf hψ hn hk he hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (by positivity))
      (volume_pos L).le)

theorem combine {m v e x t y : ℝ} (ha : m = v-e) (he : |e| ≤ t*x^4*y) :
    max (|v|-4*t*x^4*y) 0 ≤ max (|m|-3*t*x^4*y) 0 := by
  rw [ha]
  exact max_le_max (by linarith only [abs_sub_abs_le_abs_sub v e,he]) le_rfl

end Conduit
end Moat
