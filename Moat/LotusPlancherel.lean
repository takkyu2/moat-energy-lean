module

public import Moat.LotusShield

/-! # Removing the shifted pair frame by Parseval without a multiplicative loss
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

theorem vector (μ : 𝑲 → ℝ) (A : J → 𝑲 → ℝ) (Q : 𝑲 → M × J → E) (f : M → ℂ)
    (p K : 𝑲) :
    ∑ m, f m • Linen.combine μ A (fun x j => Q x (m,j)) p K =
      Linen.combine μ A (mixCol f Q) p K := by
  simp only [Linen.combine,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun x => mixCol f Q x j) = mix f (fun x m => Q x (m,j)) := rfl
  rw [he,mixed,smul_sum]
  exact sum_congr rfl fun m _ => smul_comm _ _ _

theorem dot (hμ : Fennel.Law w μ) (hA : ∀ k, (∑ j, (A j k)^2) ≤ 1)
    (Q : 𝑲 → J → E) (p K : 𝑲) :
    ‖Linen.combine μ A Q p K‖^2 ≤ ∑ j, ‖fourier (fun x => Q x j) K‖^2 := by
  refine (Skein.dot (fun j => (Linen.shift μ A j p:ℂ))
    (fun j => fourier (fun x => Q x j) K)).trans ?_
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (Linen.total hμ.pos hμ.sum hA _)

omit [Fintype X] in
theorem plancherel (hμ : Fennel.Law w μ) (hA : ∀ k, (∑ j, (A j k)^2) ≤ 1)
    (Q : 𝑲 → M × J → 𝑿) (f : M → ℂ) (k u : 𝑲) :
    ∑ P, ‖∑ m, f m • Linen.combine μ A (fun x j => Q x (m,j)) (P+u) (k+u+P)‖^2 ≤
      Skein.raw (mixCol f Q) := by
  simp only [vector]
  refine (sum_le_sum (s:=univ) fun P _ => dot hμ hA (mixCol f Q) (P+u) (k+u+P)).trans_eq ?_
  rw [sum_comm,Skein.raw,sum_comm (f:=fun x j => ‖mixCol f Q x j‖^2)]
  exact sum_congr rfl fun j _ =>
    (Equiv.sum_comp (Equiv.addLeft (k+u))
      (fun K => ‖fourier (fun x => mixCol f Q x j) K‖^2)).trans (parseval _)

end Lotus
end Moat
