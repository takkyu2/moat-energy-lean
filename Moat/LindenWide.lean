module

public import Moat.SeamBound

/-! # Using a common wide angular mask on two radial shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linden
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


open Moat.Seam
variable {A : ℝ}

theorem expand_low (hd : 0 < d) (ht : strong ψ T d) (hA : d ≤ A) :
    measurement ψ T (64*A) (d^2) =
      Record.P ψ T (Record.radial L (d^2)) (Record.radial L (d^2)) := by
  have ha' := hd.trans_le hA
  simp only [measurement,Record.P,bill,rank,innerCut,Record.radial,cut]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases he : Spectral.atom ψ T k l = 0
  · simp [he]
  by_cases hk : k ∈ shell L (d^2)
  · by_cases hl : l ∈ shell L (d^2)
    · have hu := ht k l he
      have hv : Seam.width (l+k).1 ≤ 100*d^2 := by rwa [add_comm]
      have ha := localize_tip hu (mem_shell.mp hk) (mem_shell.mp hl) hd (sq_pos_of_pos hd)
      have hb := localize_tip hv (mem_shell.mp hl) (mem_shell.mp hk) hd (sq_pos_of_pos hd)
      rw [sqrt_sq hd.le] at ha hb
      simp only [hk,hl,ite_true,near_one (by positivity : 0 < 64*A)
        (by linarith only [ha,hA] : |s k.2| ≤ 64*A),near_one (by positivity : 0 < 64*A)
        (by linarith only [hb,hA] : |s l.2| ≤ 64*A)]
    simp [hl]
  simp [hk]


theorem pay (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (hc : strong ψ T d) (hA : d ≤ A) (hA' : 64*A ≤ 1/1000) :
    |measurement ψ T (64*d) (d^2)| ≤ 32000*toll ψ N A (d^2) + 36*cost ψ (A^2) := by
  have ha := hs.pos.trans_le hA
  have ha₂ := pow_le_pow_left₀ hs.pos.le hA 2
  have ha₃ : A^2 ≤ A := pow_le_of_le_one ha.le (by linarith) (by decide : 2 ≠ 0)
  have hl : 1 ≤ A^2*L := hs.grid.trans (mul_le_mul_of_nonneg_right ha₂ (Nat.cast_nonneg _))
  have hn : (N:ℝ) ≤ A^2*volume L := hs.count.trans
    (mul_le_mul_of_nonneg_right ha₂ (volume_pos _).le)
  have ht : strong ψ T A := fun k l he =>
    (hc k l he).trans (mul_le_mul_of_nonneg_left ha₂ (by norm_num))
  have hh := Opposite.radial hψ hm (by positivity : 0 < 64*A) hA'
    (sq_pos_of_pos hs.pos) ha₂ (by linarith only [ha₃,ha]) hs.grid
  have he := P_shell hψ hm (sq_pos_of_pos ha) (by linarith only [ha₃,hA']) hl hn
  rw [←expanded ha ht] at he
  rw [expanded hs.pos hc,←expand_low hs.pos hc hA,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp he,
    toll_mono ψ N ha (sq_pos_of_pos hs.pos) le_rfl]

theorem parallel (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (hc : strong ψ T d) (hA : d ≤ A) (hA' : 64*A ≤ 1/1000) :
    |measurement ψ T d h| ≤ missed ψ N δ h + 32000*toll ψ N d h +
      (32000*toll ψ N A (d^2) + 36*cost ψ (A^2)) := by
  have ha : d ≤ 64*d := by linarith only [hs.pos]
  have hf := Seam.change hψ hm hs ha le_rfl
  have he := Opposite.radial hψ hm (hs.pos.trans_le ha) (by linarith only [hs.small])
    hs.low hs.sq (hs.lt.trans ha) hs.fine
  have hg := pay hψ hm hs hc hA hA'
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp he,abs_le.mp hg,
    toll_mono ψ N hs.pos hs.low le_rfl]

end Linden
end Moat
