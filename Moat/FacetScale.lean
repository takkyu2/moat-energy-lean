module

public import Moat.FacetChange

/-! # Match the two radial regimes at the same exchange and normal prices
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

structure Balance (d p b h a : ℝ) : Prop where
  hd : 0 < d
  hp : 0 < p
  lim : p ≤ 1/10000
  thin : 10000*d ≤ p^8
  join : √b = d*p^2
  hb : 0 < b
  ha : 0 < a
  narrow : √a ≤ p^2*√b
  start : p*a = h

namespace Balance

theorem step (f : Balance d p b h a) : p ≤ 1 := by linarith [f.lim]

theorem hh (f : Balance d p b h a) : 0 < h := f.start ▸ mul_pos f.hp f.ha

theorem ha' (f : Balance d p b h a) : h ≤ a := by
  rw [←f.start]
  exact mul_le_of_le_one_left f.ha.le f.step

theorem hdp (f : Balance d p b h a) : d ≤ p^3 := by
  linarith only [f.hd,f.thin,pow_le_pow_of_le_one f.hp.le f.step (by decide : 3 ≤ 8)]

theorem half (f : Balance d p b h a) : 2*a ≤ b := by
  have he := pow_le_pow_left₀ (sqrt_nonneg _) f.narrow 2
  rw [sq_sqrt f.ha.le,mul_pow,sq_sqrt f.hb.le,←pow_mul,show (2:ℕ)*2=4 by decide] at he
  have hm : p^4 ≤ 1/2 := by
    linarith only [pow_le_of_le_one f.hp.le f.step (by decide : 4 ≠ 0),f.lim]
  linarith only [he,mul_le_mul_of_nonneg_right hm f.hb.le]

theorem scales (f : Balance d p b h a) (hσ : σ^2=1) : Scales σ d p b := by
  refine ⟨hσ,f.hd,f.hp,f.lim,f.hdp.trans
    (pow_le_pow_of_le_one f.hp.le f.step (by decide)),f.hb,?_⟩
  have he := congrArg (·^2) f.join
  rw [sq_sqrt f.hb.le,mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide] at he
  have hp := pow_le_pow_left₀ f.hp.le f.lim 4
  linarith only [he,mul_le_mul_of_nonneg_left hp (sq_nonneg d),sq_nonneg d]

theorem root_b (f : Balance d p b h a) : √b ≤ d := by
  rw [f.join]
  exact mul_le_of_le_one_right f.hd.le (pow_le_one₀ f.hp.le f.step)

theorem ab (f : Balance d p b h a) : a ≤ b := by linarith [f.half,f.ha]

theorem ap (f : Balance d p b h a) : a ≤ p := f.ab.trans (f.scales (by norm_num : (1:ℝ)^2=1)).bp

theorem scale_gain (f : Balance d p b h a) (ht : b ≤ t) :
    √t*gain d t*√b ≤ 10001*t*√d := by
  have hd := f.hd
  have hb := f.hb
  have ht' := hb.trans_le ht
  have hh := gain_bound hd (f.scales (by norm_num : (1:ℝ)^2=1)).hd' ht'
  have ha : √t*√b ≤ t := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht)
    (sqrt_nonneg t)).trans_eq (mul_self_sqrt ht'.le)
  have he : √t*√√t*√b ≤ t*√d := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt ht'.le,sq_sqrt hd.le,sq_sqrt hb.le,sq_sqrt (sqrt_nonneg _)]
    have hc : √t*b ≤ t*d := by
      have hu := mul_le_mul ha f.root_b (sqrt_nonneg b) ht'.le
      rw [mul_assoc,mul_self_sqrt hb.le] at hu
      exact hu
    linarith only [mul_le_mul_of_nonneg_left hc ht'.le]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (sqrt_nonneg t)) (sqrt_nonneg b),he,mul_le_mul_of_nonneg_right ha (sqrt_nonneg d)]

end Balance

end Facet
end Moat
