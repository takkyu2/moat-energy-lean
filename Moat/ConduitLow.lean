module

public import Moat.Conduit

/-! # An aligned record and a small error share the two radial channels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

variable {x z a h E M P G : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {I K H : Type} [Fintype I] [Nonempty I] [Fintype K] [Fintype H]
    {T U : Bool → Mirror.Test I L} {V : Site L → Bool × K → Op I (Site L)}
    {σ f g : Site L → ℝ} {S : Bool → Site L → ℝ}


theorem low (p : Zone x z) (hr : 1 < r)
    (ht : ∀ o x, idle r (T o x)) (hu : ∀ o x v, ‖T o x v‖ ≤ 1*‖v‖)
    (hl : ∀ y, Ray.aligned (fun o => T o y (record I r ψ)))
    (hZ : Sieve.Bounded σ) (hd : 0 < δ) (hδ : δ*Ascent.width x z ≤ 1/20)
    (hC : 0 < C) (hc : b ≤ C^2)
    (he : Ray.factor Bool (4000000*1) C δ * x*z^3 ≤ t)
    (hh : ∀ i k, |S i k| ≤ C/Ascent.width x z)
    (ha : ∀ i, area (S i) ≤ b*volume L/Ascent.width x z)
    (hf : Across.UnitMask f) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (g : Site L → ℝ) :
    Ascent.width x z*(Sieve.near σ r (Ray.offset L δ x z) g f S T ψ)^2 ≤
      (r*(b*Ray.quota r T ψ)+t*volume L)*Spectral.mass ψ g := by
  have h : Ray.loadSq r S T ψ ≤ b*Ray.quota r T ψ * volume L / Ascent.width x z :=
    (Ray.split_load (A:=T) (ψ:=ψ) (r:=r) hl ha).trans_eq (by ring)
  exact Sieve.first_channel hZ hr
    (fun k => by rw [abs_of_nonneg (hf k).1]; exact (hf k).2) ht hu p hd hδ hC hh
    (fun i => Receiver.size p hC hc (ha i)) ((hf.mass_le hψ).trans hn) he h g

theorem add_cost (p : Zone x z) (hr : 1 < r) (hc : 1 < c) (hA : 1 ≤ A)
    (hb : 0 ≤ b) (he : 0 < ε) (he' : ε ≤ 1) (hδ : Ascent.inner x z ≤ 1/20)
    (ht : 0 < t) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hv : ∀ k, g k ≠ 0 → height k < Ascent.inner x z ∧ |g k| ≤ height k ∧ height k^2 ≤ β^2)
    {S : ℝ} (hs : |S + G| ≤ 3*t*x^4*volume L)
    (hm : Ascent.width x z*M^2 ≤ (r*(b*P)+t*volume L)*Spectral.mass ψ g)
    (hG : Ascent.width x z*G^2 ≤
      (rate r ε c A b*E + t*volume L)*Belt.load (Belt.count ε z) ε (Ascent.inner x z) β ψ) :
    Ascent.width x z*(max (|M+S|-3*t*x^4*volume L) 0)^2 ≤
      (rate r ε c A b*(P+E) + 2*t*volume L)*Truncated.band (β^2) ψ := by
  have h₁ := rate_bound hr he hc hA hb
  have hr' := zero_lt_one.trans hr
  have h₂ := (mul_nonneg hr'.le hb).trans h₁
  have h₃ := volume_pos L
  have h₄ := Receiver.split p he he' hδ (by positivity : 0 ≤ rate r ε c A b*E + t*volume L)
    hs hG hv (by positivity : 0 ≤ r*(b*P)+t*volume L) hm
  have h₅ : max (|M+S|-3*t*x^4*volume L) 0 ≤ |M|+max (|S|-3*t*x^4*volume L) 0 :=
    max_le (by linarith only [abs_add_le M S,le_max_left (|S|-3*t*x^4*volume L) 0])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) h₅ 2) p.width_pos.le) (h₄.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h₁ hP]

end Conduit
end Moat
