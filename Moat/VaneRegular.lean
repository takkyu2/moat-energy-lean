module

public import Moat.VaneLoss

/-! # Only the support of the far mask enters the differentiated radial factor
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

theorem mean_soft (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (hm : ∀ k, m k^2 ≤ C) (n : ℕ) :
    Soft d C n (fun k => ∑ t, Tray.distribution 𝒳 n t * m (k+t)) := by
  have he : (fun k => ∑ t, Tray.distribution 𝒳 n t * m (k+t)) = level 𝒳 m n :=
    funext fun k => (integrate m _ n k).symm
  rw [he]
  exact soften hu hu' hd hh hm n

def ripple (n : ℕ) (C R : ℝ) := 4^n*(1*(2*1+2*((-1:ℝ)^2*(4^n*(R^2*C)))))

theorem rest_soft (hd : 0 < d) (hs : step L ≤ d) (hc : 0 ≤ C)
    (hd' : 2*(step L/d) ≤ R) (hr : t+8*n*step L ≤ R)
    (hf : Soft d 1 n f) (ht : ∀ k, f k ≠ 0 → height k ≤ t) (o : Bool)
    (hm : Soft d C n (fun k => ∑ t, μ t * U o (k+t))) :
    Soft d (ripple n C R) n (fun k => f k * Sill.rest μ Tariff.band U o k) := by
  intro ρ hp x
  have hp' := step_pos L
  by_cases hl : ∃ y, Reach n x y ∧ f (ρ y) ≠ 0
  · obtain ⟨y,hy,he⟩ := hl
    have hw : 4*(step L/d)^2 ≤ R^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hd' 2]
    have hg : At d (Sq (R^2)) n (Tray.dispersion ρ) x := by
      refine Tray.band hd hs hp hw ?_
      intro z hz
      exact pow_le_pow_left₀ (height_nonneg _) (by
        linarith only [(shell_move hp hy).1,(shell_move hp hz).2,hr,ht _ he]) 2
    have hi := (hg.times (hm _ hp x)).scale (-1)
    have hj : At d (Sq 1) n (fun _ => 1) x :=
      At.const (by norm_num [Sq]) (by norm_num [Sq]) d n x
    refine ((hf _ hp x).times (hj.plus hi)).congr ?_
    intro z _
    simp only [Sill.rest,Ray.weighted,Tariff.band,Tray.dispersion]
    ring
  refine At.vanish (by unfold Sq ripple; norm_num; positivity) ?_ d
  intro y hy
  have he : f (ρ y) = 0 := by by_contra hn; exact hl ⟨y,hy,hn⟩
  simp only [he,zero_mul]

end Vane
end Moat
