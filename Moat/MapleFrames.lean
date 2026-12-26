module

public import Moat.MapleCost

/-! # Plancherel identities for one and two copies of the angular window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

open Moat.Sieve
variable {T : Site L → E →ₗ[ℂ] F}
local notation "ℱ" => Screen.χ W s
local notation "ℳ" => (10^19*(s/r))

theorem tight (h : Frame r Z) (v : Site L → E) :
    ∑ i, ∑ x, ‖Sieve.smooth (entry Z i) v x‖^2 = ∑ x, ‖v x‖^2 := by
  simp_rw [←parseval (Sieve.smooth _ _),hat_smooth,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  rw [sum_comm,←parseval v]
  simp only [←sum_mul,exact_sum h,one_mul]

theorem compose (f g : Site L → ℝ) (v : Site L → E) :
    Sieve.smooth (fun k => f k*g k) v = Sieve.smooth f (Sieve.smooth g v) := by
  funext x
  conv => lhs; rw [←synthesis (Sieve.smooth _ _) x]
  conv => rhs; rw [←synthesis (Sieve.smooth _ _) x]
  simp only [hat_smooth,Complex.ofReal_mul,smul_smul]

theorem sub (f : Site L → ℝ) (v w : Site L → E) :
    Sieve.smooth f (v-w) = Sieve.smooth f v - Sieve.smooth f w := by
  funext x
  simp only [Sieve.smooth,Pi.sub_apply,smul_sub,sum_sub_distrib]

theorem second (h : Frame r Z) (v w : Site L → E) :
    ∑ i, ∑ x, ‖Sieve.smooth (entry Z i) v x - Sieve.smooth (entry Z i) w x‖^2 =
      ∑ x, ‖v x - w x‖^2 := by
  simpa only [Maple.sub, Pi.sub_apply] using tight h (v-w)

end Maple
end Moat
