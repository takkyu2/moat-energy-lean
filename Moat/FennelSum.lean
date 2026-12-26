module

public import Moat.FennelPass

/-! # Disintegrating the three-leg quadratic form at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.PairLog

def bill (σ : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) :=
  total fun k u v => propagator σ k u v * ‖U k u v‖^2

def mass (w : ℝ) (T : 𝑲 → 𝑲 → 𝑲 → E) :=
  ∑ z, Dahlia.density w z * ∑ K, ∑ m, ‖T z K m‖^2

def pack (w : ℝ) (T : 𝑲 → 𝑲 → 𝑲 → E) (K : 𝑲) (i : 𝑲 × 𝑲) :=
  (√(Dahlia.density w i.1):ℂ) • T i.1 K i.2

theorem sum_order {G : Type} [AddCommMonoid G] (f : 𝑲 → 𝑲 → 𝑲 → G) :
    (∑ K, ∑ y : 𝑲 × 𝑲, f y.1 y.2 (K-(y.1+y.2))) = ∑ k, ∑ u, ∑ v, f k u v := by
  simp only [Fintype.sum_prod_type (α₁:=𝑲)]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.subRight (k+u)) (f k u)

theorem bill_sum (σ : ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) :
    bill σ U = ∑ K, ∑ y : 𝑲 × 𝑲,
      ‖(√(propagator σ y.1 y.2 (K-(y.1+y.2))):ℂ) • U y.1 y.2 (K-(y.1+y.2))‖^2 := by
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    sq_sqrt (Lime.prop_pos ..)]
  exact (sum_order fun k u v => propagator σ k u v * ‖U k u v‖^2).symm

theorem mass_sum (hw : 0 < w) (T : 𝑲 → 𝑲 → 𝑲 → E) :
    mass w T = ∑ K, ∑ i, ‖pack w T K i‖^2 := by
  simp only [Fintype.sum_prod_type (α₁:=𝑲),pack,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_sqrt (Dahlia.density_pos hw _).le,mass,mul_sum]
  exact sum_comm

theorem split (σ : ℝ) (U V : 𝑲 → 𝑲 → 𝑲 → E) :
    bill σ (U+V) ≤ 2*bill σ U + 2*bill σ V := by
  simp only [bill,total,Pi.add_apply,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ => by
    linarith only [mul_le_mul_of_nonneg_left (Skein.add_le (U k u v) (V k u v))
      (Lime.prop_pos σ k u v)]

end Fennel
end Moat
