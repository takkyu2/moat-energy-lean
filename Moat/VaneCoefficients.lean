module

public import Moat.VaneRegular

/-! # The explicit measured low and high inputs satisfy the multi-difference bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

open Moat.Skein Moat.Atlas Moat.Tray
variable {R : ℝ}
local notation "𝜇" => Tray.distribution (Cloud.part L u) n
local notation "𝑯" => Tariff.low α B w

def normLow (α w : ℝ) := (α⁻¹/w)^2
def normHigh (n : ℕ) (α w R : ℝ) := 4^n*(ripple n (normLow α w) R * (1/α))

theorem low_diff (hα : 0 < α) (ha : α ≤ 1) (hw : 0 < w)
    (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L)) (n : ℕ) (B : ℝ) :
    Coeff d (2*normLow α w) n (fun k o => Stem.mean (Tray.distribution 𝒳 n) (Tariff.low α B w) o k) := by
  refine Tray.average hu hu' hd hh ?_ n
  intro k
  have he (o : Bool) : Tariff.low α B w o k^2 ≤ normLow α w := by
    simpa only [normLow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Tariff.low_bound (B:=B) hα ha hw o k) 2
  rw [Ball,Fintype.sum_bool,two_mul]
  exact add_le_add (he true) (he false)

theorem high_diff (hz : Plateau.Window s r ε Z) (hα : 0 < α) (ha : α ≤ 1)
    (hw : 0 < w) (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (hs : step L ≤ d) (hd' : 2*(step L/d) ≤ R) (ht : B*w+8*n*step L ≤ R)
    (hf : Soft d 1 n f) (hf' : Tariff.Supported α B w f) (o : Bool) :
    Coeff d (normHigh n α w R) n
      (fun k j => high 𝒳 n α B w 𝒴 𝒲 𝜇 f o j k) := by
  have hm : Soft d (normLow α w) n (fun k => ∑ v, 𝜇 v * 𝑯 o (k+v)) := by
    refine mean_soft hu hu' hd hh ?_ n
    intro k
    simpa only [normLow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Tariff.low_bound (B:=B) hα ha hw o k) 2
  have hb := rest_soft (U:=𝑯) hd hs (sq_nonneg _) hd' ht hf
    (fun k hk => (hf'.2 k hk).2) o hm
  intro ρ hp x
  exact (hb ρ hp x).factor (regular_run hu hu' hd hh
    (reflected_uniform hz hα he hr o) hp n x)

end Vane
end Moat
