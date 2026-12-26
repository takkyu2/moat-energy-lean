module

public import Moat.TrayDensity
public import Moat.TrayRange
public import Moat.StemModes

/-! # Differentiated direct source with both Fourier normalizations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {w : ℝ} {χ f μ : Site L → ℝ} {U : I → Site L → ℝ}
    {ρ : Index L → Site L}

def plain (χ f : Site L → ℝ) (U : I → Site L → ℝ) (x : Index L) (i : I) :=
  (1/𝑉)*(χ (kt x)*f (first x)*f (kp x)*U i (first x))

theorem table_eq (χ f : Site L → ℝ) (U : I → Site L → ℝ) :
    Stem.table χ f U = toSymbol (plain χ f U) := by
  funext x i
  simp only [Stem.table,plain,toSymbol,kp,kt,plane,phase_comm x.2.2 0,zero_phase,
    map_div₀,map_one,Complex.conj_natCast,volume]
  push_cast
  ring

def Soft (d B : ℝ) (n : ℕ) (f : Site L → ℝ) :=
  ∀ ρ : Index L → Site L, Path ρ → ∀ x, At d (Sq B) n (fun y => f (ρ y)) x

def Coeff (d B : ℝ) (n : ℕ) (U : Site L → I → ℝ) :=
  ∀ ρ : Index L → Site L, Path ρ → ∀ x, At d (Ball B) n (fun y => U (ρ y)) x

theorem soften (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    (h : ∀ k, f k^2 ≤ B) (n : ℕ) : Soft d B n (level (Cloud.part L w) f n) :=
  fun _ hp x => regular_level hw hw' hd hh h hp n x

theorem average (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    (h : ∀ k, Ball B (fun i => U i k)) (n : ℕ) :
    Coeff d B n (fun k i => Stem.mean (distribution (Cloud.part L w) n) U i k) := by
  have he : (fun k i => Stem.mean (distribution (Cloud.part L w) n) U i k) =
      run (Cloud.part L w) (fun k i => U i k) n :=
    funext fun k => funext fun i => (expand (fun k i => U i k) _ n k i).symm
  rw [he]
  exact fun _ hp x => regular_run hw hw' hd hh h hp n x

theorem front (hχ : Soft d 1 n χ) (hf : Soft d 1 n f)
    (hU : Coeff d B n (fun k i => U i k)) (x : Index L) :
    At d (Ball (4^(3*n)*B/𝑉^2)) n (plain χ f U) x := by
  have h₁ := (hχ _ (paths L).1 x).times (hf _ (first_path L) x)
  have h₂ := (h₁.times (hf _ (paths L).2.1 x)).factor (hU _ (first_path L) x)
  apply (h₂.scale_vector (1/𝑉)).ball_up
  rw [Nat.mul_comm 3 n,pow_mul]
  exact le_of_eq (by ring)

end Tray
end Moat
