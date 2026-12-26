module

public import Moat.SaffronBlend
public import Moat.FennelOutput
public import Moat.VerbenaDispersion

/-! # The smoothed transfer kernel acts on a whole vector of windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

theorem shift_run (Z : Finset 𝑲) (μ : 𝑲 → ℝ) (H : 𝑱 → 𝑲 → ℝ)
    (n : ℕ) (k : 𝑲) (j : 𝑱) :
    Linen.shift (Tray.level Z μ n) H j k =
      Tray.run Z (fun v i => Linen.shift μ H i v) n k j := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change _ = (∑ z ∈ Z, Tray.run Z _ n (k+z) j)/Z.card
    simp only [←ih]
    simp only [Linen.shift,Tray.level_succ,div_mul_eq_mul_div,←sum_div,
      sum_mul, sub_add_eq_add_sub]
    rw [sum_comm]

theorem kernel (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w/100*L))
    (hp : ∀ k, (∑ j, (H j k)^2) ≤ 1) (hρ : Path 𝑬 ρ) (x : 𝑿) :
    At 𝑬 d (Ball 1) 12 (fun y j => Linen.shift 𝜇 H j (ρ y)) x := by
  let A := Cloud.part L (w/100)
  have hx : 0 < (A.card:ℝ) := Tray.part_pos (by positivity) (by linarith)
  have hs (k : 𝑲) : Ball 1 (fun j => Linen.shift (Fennel.seed A) H j k) :=
    Linen.total (fun i => div_nonneg (Cloud.base_unit A i).1 hx.le)
      (Fennel.seed_sum hx) hp k
  simp only [Fennel.kernel, shift_run]
  exact regular_run (w:=w/100) (by positivity) (by linarith) hd hh hs hρ 12 x

end Kelp
end Moat
