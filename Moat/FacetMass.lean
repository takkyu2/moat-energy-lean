module

public import Moat.FacetTrace

/-! # From hard-core cancellation to panel occupations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
def arcCost (ψ : Wave (Site L)) (N j : ℕ) (d p t a : ℝ) :=
  16*(traceCost ψ N j d p t a + 480*√d*cost ψ t + 180*cost ψ d) +
    20480*d*t*volume L + 6440*(kinetic ψ/t^2)

theorem arc_occupation (f : Balance d p b t a) (h : State .hard N ψ) (hσ : σ^2=1)
    (hL : 10^11 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉)
    (j : ℕ) (hj : 3 ≤ 4^j*t) (hj' : 4^j*t ≤ 12) :
    occ ψ (viewArc L σ d t) ≤ arcCost ψ N j d p t a := by
  have ht := f.hh
  have hl : 1 ≤ t*L := by linarith
  have hd := f.hd
  have hd' := (f.scales hσ).hd'
  have htd : t ≤ d := f.ha'.trans (f.ab.trans (by linarith [(f.scales hσ).bd,f.hb]))
  have hb : 0 < 320*d*t := by positivity
  have hf := face_rows σ hd hd' ht htd hl
  have hm := free_sample _ hb hf
  have hk := sample_sym ψ (beams L σ d t) (panels σ) hb
  have he := trace f hσ h hm hL hn j hj hj'
  have h₁ := (abs_le.mp (face_telescope h hm σ hk hd hd' ht hl htd le_rfl)).1
  have ho : Overlap (I := CenterIndex d) (L := L) (panels σ) 5 := panels_overlap _ hd
  have h₂ := (abs_le.mp ((model_price h hm ho ho (by norm_num) univ).telescope hk
    (by norm_num) hd (hl.trans (mul_le_mul_of_nonneg_right htd (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right htd (volume_pos _).le)) (by linarith : d ≤ 4^j*t)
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
  linarith only [Side.signal ψ σ t hd hd',he,h₁,h₂,hy,hw,hm₀,ha]

theorem arcCost_turn (ψ : Wave (Site L)) (N j : ℕ) (d p t a : ℝ) :
    arcCost (rotated ψ) N j d p t a = arcCost ψ N j d p t a := by
  simp only [arcCost,traceCost,cost,turn_kinetic]


def escape (ψ : Wave (Site L)) (N j : ℕ) (d p t a : ℝ) :=
  kinetic ψ/t^2 + 4*arcCost ψ N j d p t a

theorem concentration (f : Balance d p b t a) (hψ : State .hard N ψ)
    (hL : 10^11 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉)
    (j : ℕ) (hj : 3 ≤ 4^j*t) (hj' : 4^j*t ≤ 12) :
    (N:ℝ) ≤ occ ψ (edges L (16*d^2) t) + escape ψ N j d p t a := by
  have he {φ : Wave (Site L)} (hp : State .hard N φ) :
      occ φ (doubleArc L d t) ≤ 2*arcCost φ N j d p t a := by
    have hh (σ : ℝ) (hs : σ^2 = 1) := arc_occupation f hp hs hL hn j hj hj'
    rw [two_mul]
    exact (occ_union ..).trans (add_le_add (hh 1 (by norm_num)) (hh (-1) (by norm_num)))
  have hf := f.scales (by norm_num : (1:ℝ)^2=1)
  have ht := f.ha'.trans f.ab
  have ho : occ ψ (shell L t \ edges L (16*d^2) t) ≤ 4*arcCost ψ N j d p t a := by
    refine (occ_mono ψ (away_tips f.hd f.hh le_rfl (by linarith [hf.limit])
      (by linarith [hf.small,f.hb]))).trans ((occ_union ..).trans ?_)
    rw [turn_occ]
    have hh := he (turn_state hψ)
    rw [arcCost_turn] at hh
    linarith only [he hψ,hh]
  have hh := shell_loss hψ f.hh
  rw [band_mass,←sum_sdiff (edges_subset L (16*d^2) t)] at hh
  unfold escape
  unfold occ at ho ⊢
  linarith only [hh,ho]

end Facet
end Moat
