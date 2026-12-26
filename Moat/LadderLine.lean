module

public import Moat.LadderLocal

/-! # Separate motions of the local and distant legs of the exchanged test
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


def test (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (Z : Finset (Site L))
    (f g : Site L → ℝ) (u v : ℝ) :=
  line M ψ (cut (shell L u) f) (fun i => cut (shell L v) (Screen.front Z g i))

theorem restrict (hg : Local τ g) (Z R : Finset (Site L)) :
    (fun i => cut R (Screen.front Z g i)) =
      fun i => cut (R ∩ Prism.zone L τ) (Screen.front Z g i) := by
  rw [←Relay.cut_front,←Relay.cut_front,hg.restrict R]

theorem push (M : Family L Unit (Site L)) (ψ : Wave (Site L))
    (Z : Finset (Site L)) (f g : Site L → ℝ) (ht : t ≤ v) (w : ℝ) :
    test M ψ Z f g w v - test M ψ Z f g w t =
      line M ψ (cut (shell L w) f)
        (fun i => cut (shell L v \ shell L t) (Screen.front Z g i)) := by
  simp only [test,line,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let Q := fun x => M x () i
  change P ψ Q (cut _ f) (cut _ (Screen.front Z g i)) -
      P ψ Q (cut _ f) (cut _ (Screen.front Z g i)) = P ψ Q (cut _ f) (cut _ (Screen.front Z g i))
  rw [P_swap,P_swap ψ _ (cut _ f),P_swap ψ _ (cut _ f),←P_sub,Relay.step_mask L _ ht]

variable {rep : Repulsion}

theorem all_tail (ψ : Wave (Site L)) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (ht : 0 < t) (S : Finset (Site L)) :
    √(occ ψ (S \ shell L t)) ≤ h*√N/t := by
  have ha := sqrt_le_sqrt (occ_tail ψ (S:=S \ shell L t) ht (fun _ h => (mem_sdiff.mp h).2))
  rw [sqrt_div (kinetic_nonneg _),sqrt_sq ht.le] at ha
  exact ha.trans (div_le_div_of_nonneg_right (Spoke.energy hh he) ht.le)

theorem near_move (hψ : State rep N ψ) (hm : Free M) (hz : Frame r Z)
    (hh : 0 < h) (he : kinetic ψ ≤ h^2*N) (hf : UnitMask f) (hg : Local τ g)
    (hl : Ribbon.Layer L r w) (ht : 0 < t) (htv : t ≤ v) (hw : w ≤ 4*t) :
    |test M ψ Z f g v w - test M ψ Z f g t w| ≤
      2000*fee L r (h*√N) (count ψ h τ) t := by
  rw [test,test,←Relay.line_diff,Relay.step_mask L f htv,restrict hg Z]
  have hd := count_pos ψ h τ
  have hv : √(occ ψ (shell L w ∩ Prism.zone L τ)) ≤ count ψ h τ :=
    (Prism.budget ..).trans (budget_mono _ _ inter_subset_right)
  have hx := Relay.first hψ.unit hm hz hg.1.1
    (show shell L w ∩ Prism.zone L τ ⊆ shell L w from inter_subset_left)
    hl.pos hl.tiny hl.le hl.mesh zero_le_one
    (fun k (_ : k ∈ shell L v \ shell L t) => (abs_of_nonneg (hf k).1).trans_le (hf k).2)
  refine hx.trans ?_
  rw [mul_one,mul_assoc]
  have ha := Ladder.convert (L:=L) hz.1 ht hl.pos hw (by positivity : 0 ≤ h*√N) hd hv
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (all_tail ψ hh he ht (shell L v)) (by unfold Relay.rankFee;positivity)).trans ha)
    (by norm_num : (0:ℝ) ≤ 1000)).trans_eq (by ring)

theorem far_move (hψ : State rep N ψ) (hm : Free M) (hz : Frame r Z)
    (hh : 0 < h) (he : kinetic ψ ≤ h^2*N) (hf : UnitMask f) (hg : Local τ g)
    (hl : Ribbon.Layer L r w) (ht : 0 < t) (htv : t ≤ v) (hw : w ≤ 4*t) :
    |test M ψ Z f g w v - test M ψ Z f g w t| ≤
      8000*fee L r (h*√N) (count ψ h τ) t := by
  rw [push M ψ Z f g htv w,restrict hg Z]
  have hd := count_pos ψ h τ
  have ha (i k : Site L) (hx : Screen.front Z g i k ≠ 0) : gap k i ≤ 15*r := by
    have hu : Pane.kernel Z (k-i) ≠ 0 := fun hn => hx (by
      rw [Screen.front,←Pane.kernel,hn,zero_mul,zero_div])
    linarith only [hz.live hu,hz.1]
  have hb (k : Site L) : ∑ i, Screen.front Z g i k ^ 2 ≤ 1^2 :=
    (Screen.front_sq hz.admissible g k).trans (pow_le_pow_left₀ (hg.1.1 k).1 (hg.1.1 k).2 2)
  have hx := Relay.second (S:=(shell L v \ shell L t) ∩ Prism.zone L τ)
    hψ.unit hm hf ha (subset_refl (shell L w)) hl.pos hl.le hl.small hl.mesh zero_le_one hb
  refine hx.trans ?_
  rw [mul_one,mul_assoc]
  have hy := Ladder.convert (L:=L) hz.1 ht hl.pos hw (mul_nonneg hh.le hd) (sqrt_nonneg _)
    (sqrt_le_sqrt (occ_le hψ (shell L w)))
  have hv := (mul_le_mul_of_nonneg_left (tail ψ hh ht (shell L v) (τ:=τ))
    (by unfold Relay.rankFee;positivity : 0 ≤ Relay.rankFee L r w (occ ψ (shell L w)))).trans hy
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
  rw [fee,fee]
  have hc := count_le hψ hh he τ
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hc
      (show 0 ≤ h*(√(r*volume L)*(√t)⁻¹) by positivity),
    show 0 ≤ h*√N*(count ψ h τ*t⁻¹) by positivity]

end Ladder
end Moat
