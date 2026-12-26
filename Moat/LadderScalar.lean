module

public import Moat.LadderLocal

/-! # Vary both radial cutoffs in the centered pair without charging the total mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


theorem change (hu : ‖ψ‖ = 1) (hs : Solo T) (hf : Local τ f) (hg : Local τ g)
    (hh : 0 < h) (ht : 0 < t) (htv : t ≤ v) (htw : t ≤ w) (hw : w ≤ 4*t)
    (ht' : w ≤ τ) (hl : 1 ≤ t*L) :
    |P ψ T (cut (shell L v) f-cut (shell L t) f) (cut (shell L w) g)| ≤
      2000*fee L τ (h*count ψ h τ) (count ψ h τ) t := by
  have hv := volume_pos L
  have hx := ht.trans_le htw
  have hτ := hx.trans_le ht'
  have hd := count_pos ψ h τ
  have he := hg.1.area hx ht'
    (hl.trans (mul_le_mul_of_nonneg_right htw (Nat.cast_nonneg _)))
  have hn : √(2*area (cut (shell L w) g)+Spectral.mass ψ (cut (shell L w) g)) ≤
      1000*Relay.rankFee L τ w (fund ψ h (Prism.zone L τ)) := by
    have hm := pow_le_pow_left₀ (sqrt_nonneg _) (hg.mass ψ h (shell L w)) 2
    rw [sq_sqrt (mass_nonneg ..)] at hm
    change _ ≤ 1000*(√(τ*w*volume L)+count ψ h τ)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (mass_nonneg ..)),
      mul_pow,add_sq,sq_sqrt (by positivity)]
    linarith only [hm,he,sq_nonneg (count ψ h τ),show 0 ≤ τ*w*volume L by positivity,
      show 0 ≤ √(τ*w*volume L)*count ψ h τ by positivity]
  refine (P_bound hu hs _ _).trans ?_
  rw [mul_comm (Spectral.mass ψ _),sqrt_mul
    (add_nonneg (mul_nonneg (by positivity) (area_nonneg _)) (mass_nonneg ..))]
  refine (mul_le_mul hn (hf.drop ψ hh ht htv) (sqrt_nonneg _)
    (by unfold Relay.rankFee;positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Ladder.convert hτ ht hx hw (mul_nonneg hh.le hd)
    hd (by rfl : √(fund ψ h (Prism.zone L τ)) ≤ count ψ h τ)) (by norm_num :
      (0:ℝ) ≤ 1000)).trans_eq (by ring)

theorem step (hu : ‖ψ‖ = 1) (hs : Solo T) (d : ℝ)
    (hh : 0 < h) (ht : 0 < t) (htv : t ≤ v) (hv : v ≤ 4*t) (ht' : v ≤ τ)
    (hl : 1 ≤ t*L) :
    |Fan.pair ψ T d τ v - Fan.pair ψ T d τ t| ≤
      4000*fee L τ (h*count ψ h τ) (count ψ h τ) t := by
  have hτ := ht.trans_le (htv.trans ht')
  have hf := local_band (L:=L) hτ
  have hg := local_mate (L:=L) hτ d
  have hi := change hu hs hf hg hh ht htv htv hv ht' hl
  have ho := change hu hs hg hf hh ht htv le_rfl (by linarith) (htv.trans ht') hl
  rw [P_sub] at hi ho
  rw [P_swap ψ T (cut _ (mate d τ)),P_swap ψ T (cut _ (mate d τ))] at ho
  refine (abs_sub_le _ (P ψ T (leg τ t) (peer d τ v)) _).trans ?_
  exact (add_le_add hi ho).trans_eq (by ring)

theorem variation (hu : ‖ψ‖ = 1) (hs : Solo T) (d : ℝ)
    (hh : 0 < h) (ht : 0 < t) (htv : t ≤ v) (ht' : v ≤ τ) (hl : 1 ≤ t*L) :
    |Fan.pair ψ T d τ v - Fan.pair ψ T d τ t| ≤
      8000*fee L τ (h*count ψ h τ) (count ψ h τ) t := by
  have hd := count_pos ψ h τ
  refine (Ladder.series (U:=Fan.pair ψ T d τ) (L:=L) ht htv (mul_nonneg hh.le hd)
    hd (by norm_num : (0:ℝ) ≤ 4000) τ ?_).trans_eq (by ring)
  exact fun u w he he' hw hx => step hu hs d hh (ht.trans_le he) he' hw (hx.trans ht')
    (hl.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))

end Ladder
end Moat
