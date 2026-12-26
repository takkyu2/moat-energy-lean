module

public import Moat.HazelMix
public import Moat.HazelPrice

/-! # The projected pair source as an admissible creation field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))

open Moat.Tray Moat.Atlas
variable {x y : Index L} {n : ℕ}
local notation "𝒔" => Tray.dispersion (L:=L) first
local notation "𝒕" => Tray.dispersion (L:=L) kp
local notation "𝒟" => (fun z : Index L => den w (𝒔 z) (𝒕 z))


theorem combine (w : ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) (x : Index L) :
    ∑ i, (mix w H x i:ℂ) • fourier (fun u => T u i) x.1 =
      project w (𝒔 x) (𝒕 x) (fourier (Stem.blend H T (first x)) x.1)
        (fourier (Stem.blend H T (kp x)) x.1) := by
  rw [Stem.blended,Stem.blended,project,bias]
  simp only [smul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [mix]
  push_cast
  simp only [div_eq_mul_inv]
  module

theorem built (w : ℝ) (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) :
    Skein.build (toSymbol (entries w χ f H)) T = Skein.pad (test w χ f H T) := by
  funext x
  rw [Skein.pad,ordered,sub_add_cancel]
  change _ = _ • _ • project w (𝒔 x) (𝒕 x)
    (fourier (Stem.blend H T (first x)) x.1) (fourier (Stem.blend H T (kp x)) x.1)
  rw [← combine]
  simp only [Skein.build,toSymbol,entries,smul_sum,smul_smul,kt,kp,first,plane,
    phase_comm x.2.2 0,zero_phase,map_div₀,map_one,Complex.conj_natCast,volume]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  congr 1
  ring

open Moat.Spectral
theorem budget (ha : 0 ≤ a) (hw : 0 < w) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hc : ∀ k, f k ≠ 0 → height k ≤ c) (hp : ∀ p, 0 ≤ μ p) (hm : ∑ p, μ p = 1)
    {r : ℝ} {U : J → Mirror.Test I L} {ψ : Wave (Site L)}
    (hu : ∀ x, Ray.aligned (fun i => U i x (record I r ψ))) (hh : ∀ i, area (H i) ≤ B) :
    Skein.directPrice a (test w χ f (Stem.mean μ H) (Stem.input r U ψ)) +
      (1+a*c^2)/𝑉*(gap w (Stem.mean μ H) (Stem.input r U ψ)/2) ≤
      (1+a*c^2)/𝑉 * (B * Ray.quota r U ψ) := by
  have hv := volume_pos L
  exact (price ha hw hχ hf hc _ _).trans
    (mul_le_mul_of_nonneg_left (Ray.split_load hu
      (fun i => (Stem.area_mean hp hm H i).trans (hh i))) (by positivity))

end Hazel
end Moat
