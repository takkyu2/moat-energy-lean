module

public import Moat.SideGrid
public import Moat.Embed
public import Moat.AngularMass

/-! # Second quantization of interchange of the lattice axes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral

def turn (L : ℕ) : Site L ≃ Site L := Equiv.prodComm _ _

omit [NeZero L] in
theorem turn_g (k : Site L) : g (momentum (turn L k)) = g (momentum k) := by
  change cos (angle k.2) + cos (angle k.1) - 1 = cos (angle k.1) + cos (angle k.2) - 1
  rw [add_comm]

theorem turn_plane (k x : Site L) : plane (turn L k) (turn L x) = plane k x := by
  have he : (turn L k).1 * (turn L x).1 + (turn L k).2 * (turn L x).2 =
      k.1*x.1+k.2*x.2 := add_comm _ _
  rw [plane,phase,he]
  rfl

def rotated (ψ : Wave (Site L)) := embedWave (turn L).toEmbedding ψ

theorem turn_state {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion}
    (h : State u N ψ) : State u N (rotated ψ) :=
  embed_state (turn L).toEmbedding h

theorem turn_mode (ψ : Wave (Site L)) (k : Site L) :
    mode (turn L k) (rotated ψ) = rotated (mode k ψ) := by
  rw [mode_apply,mode_apply,rotated,rotated,fourier,fourier,map_sum]
  symm
  refine Fintype.sum_equiv (turn L) _ _ (fun x => ?_)
  rw [turn_plane,map_smul,←embed_ann]
  rfl

theorem turn_kinetic (ψ : Wave (Site L)) : kinetic (rotated ψ) = kinetic ψ := by
  rw [kinetic_eq,kinetic_eq]
  symm
  refine Fintype.sum_equiv (turn L) _ _ (fun k => ?_)
  rw [turn_mode,turn_g,rotated,embed_norm]

theorem turn_occ (ψ : Wave (Site L)) (S : Finset (Site L)) :
    occ ψ (S.map (turn L).toEmbedding) = occ (rotated ψ) S := by
  unfold occ
  rw [sum_map]
  refine sum_congr rfl fun k _ => ?_
  simpa only [rotated,embed_norm,show turn L (turn L k) = k from rfl,Equiv.coe_toEmbedding] using congrArg (fun φ => ‖φ‖^2)
    (turn_mode ψ (turn L k)).symm

def doubleArc (L : ℕ) [NeZero L] (d t : ℝ) :=
  viewArc L 1 d t ∪ viewArc L (-1) d t

def faces (L : ℕ) [NeZero L] (d t : ℝ) :=
  doubleArc L d t ∪ (doubleArc L d t).map (turn L).toEmbedding

theorem one_side (hd : 0 < d) (ht : t ≤ 1/100) (hk : k ∈ shell L t)
    (hb : c k.2 ≤ 1-16*d^2) (hy : 49/100 ≤ c k.2) : k ∈ doubleArc L d t := by
  have he := abs_le.mp (Thin.equation (mem_shell.mp hk))
  have ha : 4*d ≤ |s k.2| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith only [cs k.2,hb,mul_nonneg (by linarith : 0 ≤ c k.2)
      (by linarith [sq_nonneg d] : 0 ≤ 1-c k.2)]
  have hc : |s k.2| ≤ 89/100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    nlinarith only [cs k.2,pow_le_pow_left₀ (by norm_num) hy 2]
  have hn : s k.1 ≠ 0 := by
    intro hn
    have hx := cs k.1
    rw [hn] at hx
    nlinarith only [hx,mul_pos (by linarith [sq_nonneg d] : 0 < 1+c k.1)
      (by linarith : 0 < 1-c k.1)]
  rcases lt_or_gt_of_ne hn with hh | hh
  · exact mem_union_right _ (mem_filter.mpr ⟨hk,ha,hc,by simpa using hh⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hk,ha,hc,by simpa using hh⟩)

theorem away_tips {r : ℝ} (hd : 0 < d) (hr : 0 < r) (hrt : r ≤ t)
    (ht : t ≤ 1/100) (hrd : r ≤ 16*d^2) :
    shell L r \ edges L (16*d^2) r ⊆ faces L d t := by
  intro k hk
  have hs := shell_mono L hrt (mem_sdiff.mp hk).1
  have hx : 2*(16*d^2) ≤ c k.1 ∧ c k.1 ≤ 1-2*(16*d^2) := by
    rcases mem_union.mp (away hr hrt hrd hk) with h|h <;>
      exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  have he := abs_le.mp (Thin.equation (mem_shell.mp (mem_sdiff.mp hk).1))
  by_cases hy : 49/100 ≤ c k.2
  · exact mem_union_left _ (one_side hd ht hs (by linarith) hy)
  apply mem_union_right
  have hk' : turn L k ∈ shell L t := by
    rw [mem_shell,turn_g]
    exact mem_shell.mp hs
  exact mem_map.mpr ⟨turn L k,one_side hd ht hk'
    (show c k.1 ≤ _ by linarith) (show 49/100 ≤ c k.1 by linarith),rfl⟩

end Side
end Moat
