module

public import Moat.LotusScale
public import Moat.LotusPlancherel

/-! # Parseval contraction onto the measured low column for every pair of active momenta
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

theorem contraction (ha : 0 < a) (hμ : Fennel.Law w μ) (hZ : Frame r Z)
    (b θ : ℝ) (o : Bool) (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ)
    (d t : ℝ) (H : 𝑲 → X → ℂ) (P : 𝑲 → Bool × 𝑱 → X → ℂ)
    (η : 𝑲 → 𝑲 → 𝑿) (k u : 𝑲) :
    (8*a)^2*a * (∑ q, ‖Fennel.output a μ W F (Aster.window Z b θ o)
      (Aspen.protect d t H (Sedge.stack P ha o η)) k u q‖^2) ≤
    ∑ K, ‖extract W F (pulse a η) k u K‖^2 := by
  let Q := Aspen.protect d t H (Sedge.stack P ha o η)
  let f := fun m => ((-(8*a)*√a:ℝ):ℂ) * Fennel.coeff a W F k u m
  rw [mul_sum]
  simp only [scaled ha]
  refine (plancherel hμ (Aster.window_sq hZ b θ o) Q f k u).trans
    ((column P ha o d t H η f).trans_eq ?_)
  rw [←parseval]
  exact sum_congr rfl fun K _ => congrArg (fun v => ‖v‖^2)
    (sample (W:=W) (F:=F) (k:=k) (u:=u) (K:=K) ha η)

def standard (W : Finset 𝑲) (Y : 𝑲 → E) (K m : 𝑲) :=
  (Axial.entry W m K:ℂ) • fourier Y K

theorem project (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (Y : 𝑲 → E) (k u K : 𝑲) :
    extract W F (standard W Y) k u K =
      (Fennel.mean W F K k u:ℂ) • fourier Y K := by
  rw [extract,Fennel.mean,Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun m _ => ?_
  rw [standard,smul_smul,Dill.ratio]
  congr 1
  push_cast
  ring

end Lotus
end Moat
