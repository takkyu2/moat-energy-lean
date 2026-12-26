module

public import Moat.FacetPrices

/-! # A linear-in-width bound also on all high shells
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

def budget (L N j : ℕ) (d p a : ℝ) := 10^40*(j+2)*per L N d p a

theorem budget_pos (L N j : ℕ) (hd : 0 < d) (hp : 0 < p) (ha : 0 < a) :
    0 ≤ budget L N j d p a := by
  have := per_pos L N hd hp ha
  unfold budget
  positivity

namespace Balance

theorem exchange (f : Balance d p b h a) (ht : b ≤ t) (N : ℕ) :
    √t*gain d t/d^2*√N ≤ 10001*t*(√d/d^2/√a*√N) := by
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (f.normal_price ht)
    (sq_nonneg d)) (sqrt_nonneg _)).trans_eq (by ring)

theorem outer (f : Balance d p b h a) (ht : b ≤ t) (L N j : ℕ) :
    Crest.charge L N d t (4*(j+1)*(p*√t/d)) (4*(j+1)) ≤
      10^22*(j+1)*t*per L N d p a := by
  have hd := f.hd
  have hp := f.hp
  have ha := f.ha
  have ht' := f.hb.trans_le ht
  let A := p/d*√(volume L)
  let B := √d/d^2/√a*√N
  have hx : 0 ≤ A := by unfold A;positivity
  have hy : 0 ≤ B := by unfold B;positivity
  calc
    _ = 4*10^16*(j+1)*(t*A + √t*gain d t/d^2*√N) := by
      rw [Crest.charge]
      unfold A
      linear_combination (4*10^16*(j+1)*p/d*√(volume L)) * sq_sqrt ht'.le
    _ ≤ 4*10^16*(j+1)*(t*A + 10001*t*B) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (f.exchange ht N)) (by positivity)
    _ ≤ 10^22*(j+1)*t*(A+B) := by
      linarith only [show 0 ≤ ((j:ℝ)+1)*t*A by positivity,show 0 ≤ ((j:ℝ)+1)*t*B by positivity]

theorem change (f : Balance d p b h a) (ht : b ≤ t) (L N : ℕ) :
    6/p*changeCost L N d h a t ≤ 10^36*t*per L N d p a := by
  have ht' := f.hb.trans_le ht
  have hd := f.hd
  have hp := f.hp
  have ha := f.ha
  have h₁ := mul_le_mul_of_nonneg_right (f.switch_comm ht) (sqrt_nonneg (volume L))
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (f.switch_normal ht)
    (sq_nonneg d)) (sqrt_nonneg (N:ℝ))
  calc
    _ = 6*10^30*((√t*a/p/d^2)*√(volume L)+(√t*gain d t*(a/h)/p)/d^2*√N) := by
      rw [changeCost]
      ring
    _ ≤ 6*10^30*((t*(p/d))*√(volume L)+(10001*t*√d/√a)/d^2*√N) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = 6*10^30*t*(p/d*√(volume L) + 10001*(√d/d^2/√a*√N)) := by ring
    _ ≤ _ := by
      rw [per]
      linarith only [show 0 ≤ t*(p/d*√(volume L)) by positivity,
        show 0 ≤ t*(√d/d^2/√a*√N) by positivity]

theorem high_price (f : Balance d p b h a) (ht : b ≤ t) (L N j : ℕ) :
    highCost L N j d h a p t ≤ budget L N j d p a*t := by
  have hm := per_pos L N f.hd f.hp f.ha
  have ht' := f.hb.trans_le ht
  refine (add_le_add (f.outer ht L N j) (f.change ht L N)).trans ?_
  rw [budget]
  linarith only [show 0 ≤ (j:ℝ)*t*per L N d p a by positivity,
    show 0 ≤ t*per L N d p a by positivity]

end Balance

end Facet
end Moat
