module

public import Moat.LotusUniform

/-! # A single unsigned endpoint grid integral for all Fourier cells and both axis choices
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

variable {β : Transfer.Point → ℝ}
local notation "𝒮" => (Dill.sample w β o (Hyssop.sign o K) (k-K) u)
local notation "𝒮₀" => (Dill.sample w β o (Hyssop.sign o K))
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))

open Moat.Balsa

def score (L : ℕ) [NeZero L] (C w : ℝ) (β : Transfer.Point → ℝ) :=
  (∑ j : Site L, ∑ u : Site L, Oat.principal C false u * β (Dill.point w j u)^2)/(w^3*volume L^2)

theorem score_nonneg (hc : 0 < C) (hw : 0 < w) (L : ℕ) [NeZero L]
    (β : Transfer.Point → ℝ) : 0 ≤ score L C w β :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun u _ =>
    mul_nonneg (Oat.positive hc false u).1 (sq_nonneg _)) (mul_nonneg (pow_nonneg hw.le _)
    (sq_nonneg _))

theorem rotate (hw : 0 < w) (C : ℝ) (β : Transfer.Point → ℝ) (o i : Bool) (K : 𝑲) :
    (∑ k, ∑ u, Oat.principal C o u * (Dill.sample w β o i (k-K) u)^2) =
      score L C w β * (𝖁) := by
  rw [score,div_mul_cancel₀ _ (mul_pos (pow_pos hw _) (pow_pos (volume_pos L) _)).ne']
  refine Fintype.sum_equiv ((Equiv.subRight K).trans (spin L o i).toEquiv) _ _ fun k => ?_
  refine Fintype.sum_equiv (spin L o i).toEquiv _ _ fun u => ?_
  rw [Oat.principal,←spin_jac o i u]
  rfl

theorem exact_cost (hw : 0 < w) (C : ℝ) (β : Transfer.Point → ℝ) (o : Bool)
    (Y : 𝑲 → E) :
    cost (Oat.principal C o) (ideal w β o Y) =
      score L C w β * (𝖁) * ∑ K, ‖fourier Y K‖^2 := by
  simp only [cost,ideal,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_sum]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [←rotate hw C β o (Hyssop.sign o K) K]
  simp only [sum_mul,mul_assoc]

end Lotus
end Moat
