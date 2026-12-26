module

public import Moat.PrismWidth

/-! # Angular decay outside the two arcs and a fixed-momentum bound inside
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L

theorem weight_off (n : Narrow d t p) (hl : l ∈ shell L (3*t))
    (hq : q ∈ shell L t) (hg : gap (l+q) P ≤ 12*t)
    (ha : l ∉ arcs t p P) :
    Side.weight (Crest.broad d t) t l q ≤ p^3 := by
  rw [Side.weight,ite_eq_left n.wide.1,inverseBand]
  split
  next hx =>
    have hs : p^4 ≤ |s l.2-s q.2| := by
      by_contra! hn
      apply ha
      rcases two_arcs n.small.1 n.small.2.1 (mem_shell.mp hl) (mem_shell.mp hq)
        hg hx hn.le with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,hx,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hl,hx,h⟩)
    have hb : 0 < Crest.broad d t := n.hd.trans_le
      (Crest.widen ((le_max_left ..).trans (n.width.trans n.coarse)) t)
    have hp := n.hp
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (hs.trans (le_add_of_nonneg_left hb.le))
      (by positivity : 0 ≤ p^3)
    linarith only [n.wide.2,hh]
  have hp := n.hp
  rw [mul_zero]
  positivity

theorem bound (n : Narrow d t p) (hr : 0 < r) (hrt : r ≤ t)
    (hl : l ∈ shell L (3*t)) (hq : q ∈ shell L t) (hg : gap (l+q) P ≤ 12*t) :
    Crest.envelope d t r l q ≤ bar d t p P l := by
  have hd' := (le_max_left ..).trans (n.width.trans n.coarse)
  have hb : 0 < Crest.broad d t := n.hd.trans_le (Crest.widen hd' t)
  rw [bar,show (10:ℝ)^11 = 100000000000 by norm_num]
  split
  · exact (Crest.envelope_max n.hd hd' hr.le ..).trans
      (mul_le_mul_of_nonneg_left (cap_mono d hrt) (by norm_num : (0:ℝ) ≤ 100000000000))
  next ha =>
    rw [Crest.envelope,allowance,Crest.stretch,mul_div_cancel_left₀ _ (by positivity),
      mul_assoc (100000000000:ℝ) p]
    refine mul_le_mul_of_nonneg_left ((min_le_right ..).trans ?_) (by norm_num : (0:ℝ) ≤ 100000000000)
    have hw := weight_off n hl hq hg ha
    exact (mul_le_mul (div_le_div_of_nonneg_right hrt (sq_nonneg _)) hw
      (Side.weight_nonneg hb ..) (div_nonneg n.ht.le (sq_nonneg _))).trans n.cap_gain

end Prism
end Moat
