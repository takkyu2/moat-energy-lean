module

public import Moat.FacetScale

/-! # A single homogenous bound after matching at the switching radius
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
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

def per (L N : ℕ) (d p a : ℝ) :=
  p/d*√(volume L) + √d/d^2/√a*√N

theorem per_pos (L N : ℕ) (hd : 0 < d) (hp : 0 < p) (ha : 0 < a) :
    0 ≤ per L N d p a := by unfold per;positivity

namespace Balance

theorem low_price (f : Balance d p b h a) (ht : 0 < t) (htb : t ≤ b)
    (L N : ℕ) : localCost L N d a p t ≤ 10^32*t*per L N d p a := by
  have hd := f.hd
  have hp := f.hp
  have hx := (sqrt_le_sqrt htb).trans_eq f.join
  have he : √t/(p*d^2) ≤ p/d := by field_simp;linarith only [hx]
  rw [localCost,per]
  gcongr

theorem normal_price (f : Balance d p b h a) (ht : b ≤ t) :
    √t*gain d t ≤ 10001*t*√d/√a := by
  have hg := gain_good f.hd t
  rw [le_div_iff₀ (sqrt_pos.mpr f.ha)]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt f.ab) (by positivity)).trans
    (f.scale_gain ht)

theorem switch_comm (f : Balance d p b h a) (ht : b ≤ t) :
    √t*a/p/d^2 ≤ t*(p/d) := by
  have hd := f.hd
  have hp := f.hp
  have ht' := f.hb.trans_le ht
  have ha : a ≤ √t*d*p^2 := by
    rw [mul_assoc,←f.join]
    exact f.ab.trans ((mul_self_sqrt f.hb.le).symm.trans_le
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ht) (sqrt_nonneg _)))
  field_simp
  have he := mul_le_mul_of_nonneg_left ha (sqrt_nonneg t)
  rw [←mul_assoc,←mul_assoc,←sq,sq_sqrt ht'.le] at he
  linarith only [he]

theorem switch_normal (f : Balance d p b h a) (ht : b ≤ t) :
    √t*gain d t*(a/h)/p ≤ 10001*t*√d/√a := by
  have hp := f.hp
  have ha := f.ha
  have hg := gain_good f.hd t
  have he := mul_le_mul_of_nonneg_left f.narrow
    (show 0 ≤ √t*gain d t by positivity)
  have hh := mul_le_mul_of_nonneg_left (f.scale_gain ht) (sq_nonneg p)
  rw [←f.start]
  field_simp
  linarith only [he,hh]

end Balance

end Facet
end Moat
