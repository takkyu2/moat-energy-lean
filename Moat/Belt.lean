module

public import Moat.ShearLimit
public import Moat.TrioShell

/-! # A geometric grid of radial payoffs above a moving cutoff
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


def pay (ε δ : ℝ) (i : ℕ) := (1+ε)^i * (10*δ/ε)
def edge (ε δ : ℝ) (i : ℕ) := pay ε δ i + 2*δ
def count (ε z : ℝ) := ⌈z^4/log (1+ε)⌉₊

theorem positive (he : 0 < ε) (hd : 0 < δ) (i : ℕ) : 0 < pay ε δ i := by
  unfold pay
  positivity

theorem increasing (he : 0 < ε) (hd : 0 < δ) : StrictMono (pay ε δ) :=
  fun _ _ h => mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by linarith only [he] : 1 < 1+ε) h) (by positivity)

theorem ordered (he : 0 < ε) (hd : 0 < δ) : StrictMono (edge ε δ) :=
  fun _ _ h => add_lt_add_left (increasing he hd h) _

theorem pay_lower (he : 0 < ε) (hd : 0 < δ) (i : ℕ) : 10*δ ≤ ε*pay ε δ i := by
  have h := (increasing he hd).monotone (Nat.zero_le i)
  rw [pay,pow_zero,one_mul,div_le_iff₀' he] at h
  exact h

theorem pay_min (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (i : ℕ) : δ ≤ pay ε δ i := by
  have h := pay_lower he hd i
  linarith only [hd,h,mul_le_of_le_one_left (positive he hd i).le he']

theorem pay_next (ε δ : ℝ) (i : ℕ) : pay ε δ (i+1) = (1+ε)*pay ε δ i := by
  rw [pay,pay,pow_succ'];ring

theorem steps (he : 0 < ε) (hz : 1 ≤ z) :
    (count ε z:ℝ) ≤ (1/log (1+ε) + 1)*z^4 := by
  have hl := log_pos (by linarith : 1 < 1+ε)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ z^4/log (1+ε))
  rw [count,add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith only [ht,one_le_pow₀ (n:=4) hz]

theorem reaches (s : Zone x z) (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ pay ε (Ascent.inner x z) (count ε z) := by
  have hx := s.pos
  have hd := Shear.inner_pos s
  have hl := log_pos (by linarith : 1 < 1+ε)
  have hm := (div_le_iff₀ hl).mp (Nat.le_ceil (z^4/log (1+ε)))
  rw [←log_pow] at hm
  conv at hm => lhs;rw [s.value,ell]
  have hp := (log_le_log_iff (by positivity) (by positivity)).mp hm
  rw [pay]
  have h : x^4 ≤ 10*Ascent.inner x z/ε := by
    have ht := pay_min he he' hd 0
    rw [pay,pow_zero,one_mul] at ht
    exact (pow_le_pow_of_le_one hx.le s.tiny (by decide : 2 ≤ 4)).trans
      ((le_mul_of_one_le_right (sq_nonneg x) (one_le_pow₀ (n:=22) s.one)).trans ht)
  exact ((div_le_iff₀ (by positivity)).mp hp).trans (mul_le_mul_of_nonneg_left h (by positivity))

end Belt
end Moat
