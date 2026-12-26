module

public import Moat.BambooBranch
public import Moat.BambooShell
public import Moat.YarrowResult

/-! # The full-mode occupation at one site costs only a thin-shell fraction of its local mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

open Moat.Mirror Moat.Aegis
local notation "𝑯" => main I r S
local notation "𝑭" => main I r (∅ : Finset 𝑲)
local notation "𝑿" => Space I 𝑲
local notation "𝒀" => Wave 𝑿

open Moat.LocalTest
variable {v : Wave (Space I (Site L))}

theorem recover (hZ : Frame s Z) (hs : S ⊆ shell L s) (x : 𝑲) (v : 𝒀) :
    (lower (𝑭 x) v - lower (𝑯 x) v) =
      ∑ y, packet (filterShell Z s) x y • (lower (𝑭 y) v-lower (𝑯 y) v) := by
  let u := fun y => lower (𝑭 y) v-lower (𝑯 y) v
  have he (k : 𝑲) : fourier (Sieve.smooth (filterShell Z s) u) k = fourier u k := by
    rw [Sieve.hat_smooth]
    by_cases hk : k ∈ S
    · have hh : filterShell Z s k = 1 := by
        apply core hZ
        norm_num
        linarith only [show height k ≤ s from mem_shell.mp (hs hk),hZ.1]
      rw [hh,Complex.ofReal_one,one_smul]
    have hh : fourier u k = 0 := by
      simp only [u,fourier,smul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (agree r hk v)
    rw [hh,smul_zero]
  rw [show lower (𝑭 x) v - lower (𝑯 x) v = u x by rfl,←synthesis u x]
  simp_rw [←he]
  exact synthesis _ _

theorem local_le (d : ℝ) (H : 𝑲 → X → ℂ) (x : 𝑲) (v : Wave X) :
    ‖lower (H x) v‖^2 ≤ localMass (crop d x H) v := by
  rw [mass_crop]
  have hm := single_le_sum (f:=fun y => Twill.mask d (y-x)*‖lower (H y) v‖^2)
    (fun _ _ => mul_nonneg (Twill.mask_pos ..) (sq_nonneg _)) (mem_univ x)
  rwa [sub_self,mask_zero,one_mul] at hm

theorem site (hZ : Frame s Z) (hd : 0 < d) (hl : 128/(s*L) ≤ d)
    (hL : 1 ≤ s*L) (hs : S ⊆ shell L s) (x : 𝑲) (v : 𝒀) :
    ‖lower (𝑭 x) v‖^2 ≤ (2+3072*s)*localMass (crop d x 𝑯) v +
      (3072*s)*localMass (crop d x 𝑭) v := by
  have hh := Skein.add_le (lower (𝑭 x) v-lower (𝑯 x) v) (lower (𝑯 x) v)
  rw [sub_add_cancel,recover hZ hs] at hh
  have h := packet_bound hZ hd hl hL x (fun y => lower (𝑭 y) v-lower (𝑯 y) v)
  have h₁ := sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (Yarrow.diff_sq (lower (𝑭 y) v) (lower (𝑯 y) v))
      (Twill.mask_pos d (y-x))
  have h₂ := h.trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) hZ.1.le))
  have h₃ := local_le d 𝑯 x v
  simp only [mul_add,mul_left_comm (Twill.mask _ _) (2:ℝ),sum_add_distrib,←mul_sum] at h₂
  rw [mass_crop] at h₃
  rw [mass_crop,mass_crop]
  linarith only [h₂,hh,h₃]

end Bamboo
end Moat
