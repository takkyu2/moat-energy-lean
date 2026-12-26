module

public import Moat.LotusColumn

/-! # A three-index norm for the density-rescaled physical columns
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

variable {Q : Site L → Site L × Axial.Label L → E}
    {T : Site L → Site L → E}
local notation "𝛾" => ((-(8*a)*√a:ℝ):ℂ)
local notation "𝖋" => (fun m => 𝛾 * Fennel.coeff a W F k u m)
local notation "𝑷" => (Aster.window Z b θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {U V G : Site L → Site L → Site L → E} {q : Site L → ℝ} {B : ℝ}
local notation "𝖁" => w^3 * 𝑽^2

def cost (q : 𝑲 → ℝ) (U : 𝑲 → 𝑲 → 𝑲 → E) :=
  ∑ k, ∑ u, q u * ∑ K, ‖U k u K‖^2

def mass (U : 𝑲 → 𝑲 → 𝑲 → E) := cost (fun _ => 1) U

omit [InnerProductSpace ℂ E] in
theorem sum (U : 𝑲 → 𝑲 → 𝑲 → E) :
    mass U = ∑ K, ∑ k, ∑ u, ‖U k u K‖^2 := by
  simp only [mass,cost,one_mul]
  rw [sum_comm (f:=fun K k => ∑ u, ‖U k u K‖^2)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem add (U V : 𝑲 → 𝑲 → 𝑲 → E) :
    mass (U+V) ≤ 2*mass U+2*mass V := by
  simp only [sum,Pi.add_apply,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => Skein.add_le ..

omit [InnerProductSpace ℂ E] in
theorem bound_weight (hq : ∀ u, q u ≤ H) (U : 𝑲 → 𝑲 → 𝑲 → E) :
    cost q U ≤ H*mass U := by
  simp only [mass,cost,one_mul,mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun u _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hq u) (sq_nonneg _)

omit [InnerProductSpace ℂ E] in
theorem move (hq : ∀ u, 0 ≤ q u) (he : 0 < d) (U V : 𝑲 → 𝑲 → 𝑲 → E) :
    cost q U ≤ (1+d)*cost q V+(1+1/d)*cost q (U-V) := by
  simp only [cost,Pi.sub_apply,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun K _ => ?_
  rw [mul_left_comm (1+d),mul_left_comm (1+1/d),←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hq u)
  have h : ‖U k u K‖ ≤ ‖V k u K‖+‖U k u K-V k u K‖ :=
    le_trans (le_of_eq (congrArg norm (show U k u K = V k u K+(U k u K-V k u K) by abel)))
      (norm_add_le ..)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (d*‖V k u K‖-‖U k u K-V k u K‖)]

theorem compare (h₁ : mass (U-V) ≤ H) (h₂ : mass (V-G) ≤ B) :
    mass (U-G) ≤ 2*H+2*B := by
  rw [←sub_add_sub_cancel U V G]
  exact (add ..).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    (mul_le_mul_of_nonneg_left h₂ zero_le_two))

end Lotus
end Moat
