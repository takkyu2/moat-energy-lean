module

public import Moat.LotusShield

/-! # Rescaling the four-body cost and factoring out the measured density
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

def pulse (a : ℝ) (η : 𝑲 → M → E) (K : 𝑲) (m : M) :=
  (√a:ℂ) • fourier (fun x => η x m) K

def extract (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (T : 𝑲 → 𝑲 → E) (k u K : 𝑲) :=
  ∑ m, ((F m k u/Dill.total W:ℝ):ℂ) • T K m

theorem sample (ha : 0 < a) (η : 𝑲 → 𝑲 → E) :
    fourier (mix 𝖋 η) K = extract W F (pulse a η) k u K := by
  rw [mixed,extract]
  refine sum_congr rfl fun m _ => ?_
  rw [pulse,smul_smul]
  congr 1
  unfold Fennel.coeff
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1
  field_simp

theorem scaled (ha : 0 < a) :
    (8*a)^2*a * ‖𝓞 k u P‖^2 =
      ‖∑ m, 𝖋 m • Linen.combine μ 𝑷 (fun x j => Q x (m,j)) (P+u) (k+u+P)‖^2 := by
  have he : ‖𝛾‖^2 = (8*a)^2*a := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,neg_sq,sq_sqrt ha.le]
  rw [←he,←mul_pow,←norm_smul]
  simp only [Fennel.output,Linen.output,smul_sum,smul_smul]

end Lotus
end Moat
