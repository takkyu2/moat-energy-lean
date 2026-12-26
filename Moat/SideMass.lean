module

public import Moat.SideRows
public import Moat.SideRadial

/-! # Uniform occupation bound outside the four tips of the moat
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}

variable {M : Family L (CenterIndex d) (CenterIndex d)}


def arcCost (ψ : Wave (Site L)) (N j : ℕ) (d t q : ℝ) :=
  16*(faceCost ψ N j d q + 480*√d*cost ψ t + 180*cost ψ d) +
    20480*d*t*volume L + 6440*(kinetic ψ/t^2)

theorem arc_occupation {q : ℝ} (h : State .hard N ψ)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (htd : t ≤ d) (hq : 0 < q) (hqt : q ≤ t) (hL : 1 ≤ q * L)
    (hn : (N : ℝ) ≤ q * volume L) (hq' : 100000000*q ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    occ ψ (viewArc L σ d t) ≤ arcCost ψ N j d t q := by
  have ht := hq.trans_le hqt
  have hl := hL.trans (mul_le_mul_of_nonneg_right hqt (Nat.cast_nonneg _))
  have hb : 0 < 320*d*t := by positivity
  have hf := face_rows σ hd hd' ht htd hl
  have hm := free_sample _ hb hf
  have hk := sample_sym ψ (beams L σ d t) (panels σ) hb
  have he := full_trace h hm hd hd' hσ hq hL hn hq' j hj hj'
  have h₁ := (abs_le.mp (face_telescope h hm σ hk hd hd' ht hl htd le_rfl)).1
  have ho : Overlap (I := CenterIndex d) (L := L) (panels σ) 5 := panels_overlap _ hd
  have h₂ := (abs_le.mp ((model_price h hm ho ho (by norm_num) univ).telescope hk
    (by norm_num) hd (hL.trans (mul_le_mul_of_nonneg_right (hqt.trans htd) (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right (hqt.trans htd) (volume_pos _).le)) (by linarith : d ≤ 4^j*q)
    (subset_univ _))).1
  have hfocus (a : ℝ) : (fun i : CenterIndex d => cut (shell L a) (panels σ i)) = beams L σ d a := rfl
  simp only [level,model_rect,hfocus] at h₁ h₂
  have hy := sample_bound _ hb hf h.unit
  have hw := mask_tail ψ _ ho ht
  have hm₀ := cut_smaller ψ (I := CenterIndex d) (panels σ) (shell L t)
  have ha := absorb (kinetic_nonneg ψ) (maskMass_nonneg ψ (I := CenterIndex d) (panels σ)) t
  rw [show 40 * √(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/t =
    2 * (20 * √(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/t) by ring] at ha
  have hfoc (i : CenterIndex d) : cut (shell L t) (panels σ i) = beams L σ d t i := rfl
  simp only [hfoc] at hw hm₀
  unfold arcCost
  linarith only [signal ψ σ t hd hd',he,h₁,h₂,hy,hw,hm₀,ha]

end Side
end Moat
