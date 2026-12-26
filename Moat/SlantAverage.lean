module

public import Moat.SlantNorm

/-! # Localized normal and exchange terms for an aligned detector
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Crest
variable {M : Family L (CenterIndex d) (CenterIndex d)}

structure Setup (d t p a u : ℝ) (S T : Finset (Site L)) : Prop where
  hd : 0 < d
  hd' : d ≤ 1/1000
  ht : 0 < t
  hL : 1 ≤ t*L
  small : 100000000*t ≤ d^2
  hu : 0 ≤ u
  hu' : u ≤ 4
  hp : 0 < p
  hs : S ⊆ shell L t
  ht' : T ⊆ shell L t
  align : ∀ k ∈ S, Aligned u p k
  width : a ≤ p

theorem average (f : Setup d t p a u S T)
    (hψ : State rep N ψ) (hM : Free M) (hm : FitsWidth L r m) (hn : FitsWidth L a n)
    (hpa : p*a ≤ r) (hrt : r ≤ t)
    (W : VectorMask L (CenterIndex d) (CenterIndex d))
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ envelope d t r l q) :
    |rect (bundle ψ M (smear (box L u m n) W)) S T| ≤ bill ψ T d a t*√(occ ψ S) := by
  have hh : ∀ k ∈ S, ∀ z ∈ box L u m n, k+z ∈ shell L (3*t) :=
    fun k hk _ hz => push hm hn f.hu f.hu' f.hp hpa
      ((by rw [sq];exact mul_le_mul_of_nonneg_right f.width hn.pos.le : a^2 ≤ p*a).trans hpa)
      hrt (f.hs hk) (f.align k hk) hz
  have hv := volume_pos L
  have ht := f.ht
  have he := weighted_smear (T:=T) (by positivity) hψ.unit hM
    (buffer f.hu hm.le hn.le hm.count hn.count) W hh
    (fun l hl q hq => (hw l hl q (f.ht' hq)).trans (envelope_max f.hd f.hd' hm.pos.le t l q))
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (f.ht' hq)) 2)).trans
        (envelope_sum f.hd f.hd' f.ht f.hL hm.pos.le q))
  rw [gain_start f.hd f.hd' f.ht f.small,sq_sqrt f.hd.le] at he
  have hc := bill_nonneg ψ T d a f.ht
  have hs := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hs]
  refine he.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (diagonal f.ht f.hL f.ht' f.hd hm.pos hrt)
      (normal hm hn u f.hd f.ht hrt (occ_nonneg ψ T))).trans ?_) hs)
  rw [bill,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10^28*t*(√t/d^2*√𝑉))*
    (10^28*t*(√d/d^2/√a*√(occ ψ T))) by positivity]

end Slant
end Moat
