module

public import Moat.CottonResult

/-! # Uniform trimer cost of the sampled profile with two orientations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hemp

open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m P z l j K p q : Site L} {o : Bool}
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

open Moat.Fennel Moat.PairLog
variable {Q : Site L → Site L × Axial.Label L → E}
    {U : Site L → Site L → Site L → E} {p₀ : ℝ}
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝜶" => (1/(2*C))
local notation "𝑩" => (R*w)
local notation "𝑻" => (16*(R*w))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {G : Bool → Site L → Site L → Site L → E}
local notation "𝑮" => (∑ i, G i)


variable {I : Type} [Fintype I] [Nonempty I]
    {A : Bool → Site L → Site L → Site L → Wave (Mirror.Space I (Site L))}
    {Y₀ : Bool → Site L → E}
local notation "𝑿" => Wave (Mirror.Space I (Site L))
local notation "𝓐" => (∑ i, A i)
local notation "𝓘" => (∑ i, Cumin.ideal w β i (Y₀ i))
local notation "𝓖" => Ginkgo.transport r
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)

def constant (C : ℝ) := 4*Cumin.constant C*C^2

theorem one (h : Dill.Tame C β) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (o : Bool) (Y : 𝑲 → E) :
    Fennel.bill σ (Cumin.ideal w β o Y) ≤ Cumin.constant C*w*𝑽^2*C^2 *
      ∑ K, ‖fourier Y K‖^2 := by
  refine Cumin.measure h.pos hw hh hl ?_ ?_ σ
  · intro k u v hv
    exact Cumin.of_sample h hw (Poppy.sample (Y:=fun _ => Y) (o:=o) hv).1
  intro k u v
  rw [Cumin.ideal,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)

theorem ideal (h : Dill.Tame C β) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (hm : (∑ o, ∑ K, ‖fourier (Y₀ o) K‖^2) ≤ 2*(a*𝑽)) :
    Fennel.bill σ 𝓘 ≤ constant C*(w*𝑽^2*(a*𝑽)) := by
  have hc := h.pos
  have hv := volume_pos L
  rw [Fintype.sum_bool] at hm ⊢
  refine (Fennel.split ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (one h hw hh hl true (Y₀ true)) zero_le_two)
    (mul_le_mul_of_nonneg_left (one h hw hh hl false (Y₀ false)) zero_le_two)).trans ?_)
  have ht : 0 ≤ Cumin.constant C := by unfold Cumin.constant; positivity
  rw [←mul_add,←mul_add,←mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(Cumin.constant C*w*𝑽^2*C^2))).trans_eq ?_
  unfold constant
  ring

end Hemp
end Moat
