module

public import Moat.BeltUniform

/-! # Exact plateau, positive weights and joint kinetic control on every fixed band
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}

open Moat.Relay Moat.Mirror Moat.Spectral
variable {I J K H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype H]
    {ψ : Wave (Site L)} {Z : Finset (Site L)} {V : Site L → K → Op I (Site L)}
    {B : K → J → Site L → ℝ} {Q : H → Site L → ℝ} {W : Site L → K × J → ℝ}
    {r c a t η α A : ℝ} {u : Repulsion}


theorem retained (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hβ : β ≤ 1) (hn : 1 ≤ pay ε δ N)
    (hk : pay ε δ 0 + 4*δ ≤ height k) (hk' : height k < β-4*δ)
    (hq : pay ε δ 0 + 4*δ ≤ height q) (hq' : height q < β-4*δ)
    (ha : 3*height q ≤ R*height k) (hb : 3*height k ≤ R*height q) :
    mask N ε δ β R k q = 1 := by
  have h : mask N ε δ β R k q = total N ε δ β k * total N ε δ β q := by
    rw [mask,Orbit.cover,total,total,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : slot ε δ β i k = 0
    · simp [hi]
    by_cases hj : slot ε δ β j q = 0
    · simp [hj]
    rw [stop he he' hd hd' hi hj ha hb,one_mul]
  rw [h,full hd hd' hβ hn hk hk',full hd hd' hβ hn hq hq',one_mul]

theorem unit (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hr : 1 ≤ R) (N : ℕ) (β : ℝ) (k q : Site L) :
    0 ≤ mask N ε δ β R k q ∧ mask N ε δ β R k q ≤ 1 := by
  have hv (k q : Site L) : 0 ≤ tail N ε δ β R k q :=
    sum_nonneg fun i _ => mul_nonneg (nonneg he hd _ _ _) (small_good he hd hd' ..).1
  have hn (k : Site L) : 0 ≤ total N ε δ β k := sum_nonneg fun _ _ => nonneg he hd _ _ _
  constructor
  · rw [mask,Orbit.cover]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (links_good ε δ R i j).1
      (mul_nonneg (nonneg he hd β i k) (nonneg he hd β j q))
  have hh := mul_le_mul (limited hd hd' N ε β k) (limited hd hd' N ε β q) (hn q) zero_le_one
  linarith only [hh,hv k q,hv q k,split he hd hr N β k q]

theorem both {f : Site L → ℝ} {F G P Q : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (s : Zone x z) (hb : β^2 ≤ b)
    (hl : ∀ k, f k ≠ 0 → height k < δ ∧ |f k| ≤ height k ∧ height k^2 ≤ b)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : Ascent.width x z*F^2 ≤ P*Spectral.mass ψ f)
    (hy : Ascent.width x z*G^2 ≤ Q*load N ε δ β ψ) :
    Ascent.width x z*(|F|+|G|)^2 ≤ (P+Q)*Truncated.band b ψ :=
  Orbit.both s.width_pos.le (nonneg he hd β) (limited hd hd' N ε β)
    (fun _ _ => within he he' hd hd' hb) hl hp hq hx hy

end Belt
end Moat
