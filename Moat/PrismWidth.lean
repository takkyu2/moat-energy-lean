module

public import Moat.PrismCell

/-! # Scales at which the tangency count improves the commutator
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

structure Narrow (d t p : ℝ) : Prop where
  hd : 0 < d
  ht : 0 < t
  hp : 0 < p
  bound : p ≤ 1/100
  thin : 10000*d ≤ p^8
  critical : √t*p ≤ d

namespace Narrow

theorem width (n : Narrow d t p) : max d (10000*√t) ≤ p^7 := by
  have hp := n.hp
  refine max_le ?_ ?_
  · linarith only [n.hd,n.thin,pow_le_pow_of_le_one hp.le
      (show p ≤ 1 by linarith [n.bound]) (by decide : 7 ≤ 8)]
  rw [←mul_le_mul_iff_left₀ hp]
  linarith only [n.thin,n.critical]

theorem coarse (n : Narrow d t p) : p^7 ≤ 1/1000 := by
  have he := pow_le_pow_left₀ n.hp.le n.bound 7
  linarith only [he]

theorem small (n : Narrow d t p) : 3*t ≤ 1/100 ∧ t ≤ p^4 ∧ t ≤ p^2 := by
  have ha : 10000*√t ≤ p^7 := (le_max_right ..).trans n.width
  have hh := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,sq_sqrt n.ht.le,←pow_mul] at hh
  have he (i : ℕ) (hi : i ≤ 7*2) : t ≤ p^i := by
    linarith only [n.ht,hh,pow_le_pow_of_le_one n.hp.le (show p ≤ 1 by linarith [n.bound]) hi]
  exact ⟨by linarith only [he 7 (by decide),n.coarse],he 4 (by decide),he 2 (by decide)⟩

theorem wide (n : Narrow d t p) :
    100000000*t ≤ (Crest.broad d t)^2 ∧ Crest.broad d t ≤ p^7 := by
  rw [Crest.broad,min_eq_right (n.width.trans n.coarse)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 10000*√t) (le_max_right d _) 2
  rw [mul_pow,sq_sqrt n.ht.le] at h
  exact ⟨by linarith only [h],n.width⟩

theorem cap_gain (n : Narrow d t p) : t/d^2*p^3 ≤ p*cap d t := by
  have hp := n.hp
  have hd := n.hd
  have ht := n.ht
  have hu := pow_le_pow_left₀ (by positivity) n.critical 2
  rw [mul_pow,sq_sqrt ht.le] at hu
  rw [cap,mul_min_of_nonneg _ _ hp.le,le_min_iff]
  constructor
  · field_simp
    linarith only [hu]
  have hh : p^3 ≤ p := pow_le_of_le_one hp.le (by linarith [n.bound]) (by decide)
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Narrow

end Prism
end Moat
