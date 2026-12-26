module

public import Moat.PatchSize

/-! # A flat core and a short transition for the complementary cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}

theorem edge (s : Zone x z) (he : 0 < ε) (hb : 0 < b)
    (h : 30/ε/b ≤ z) (hz : 21 ≤ z) :
    3*Belt.pay ε (Ascent.inner x z) 0 ≤ 4^⌈z^2⌉₊ * (b*x^2*z^2) := by
  have hx := s.pos
  have hz' := s.zpos
  have hh : 30/ε/b*z^20 ≤ 4^⌈z^2⌉₊ := by
    apply power
    rw [log_mul (by positivity) (by positivity),log_pow]
    have hv := log_le_sub_one_of_pos (show 0 < 30/ε/b by positivity)
    norm_num
    linarith only [hv,h,log_le_sub_one_of_pos hz',mul_le_mul_of_nonneg_right hz hz'.le]
  rw [Belt.pay,pow_zero,one_mul,Ascent.inner]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ b*x^2*z^2))
  field_simp
  ring

theorem core (s : Zone x z) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : Ascent.inner x z ≤ 1/20) (hδ : 8*Ascent.inner x z ≤ β)
    (ht : d < Ascent.inner x z) (k : Site L) (hk : height k ≤ d) :
    middle x z ε β k = 1 := by
  have hh := Shear.inner_pos s
  have hz : Belt.total (Belt.count ε z) ε (Ascent.inner x z) β k = 0 :=
    sum_eq_zero fun _ _ => not_ne_iff.mp fun hn =>
      not_lt_of_ge (Belt.high he he' hh hd hn) (hk.trans_lt ht)
  rw [middle,Fringe.center,ite_eq_left (by linarith),hz,sub_zero]

theorem fill (s : Zone x z) (he : 0 < ε) (he' : ε ≤ 1) (hβ : β ≤ 1) (hb : 0 < b)
    (hd : Ascent.inner x z ≤ 1/20) (hδ : 8*Ascent.inner x z ≤ β)
    (h : 30/ε/b ≤ z) (hz : 21 ≤ z) (k : Site L) (hk : middle x z ε β k ≠ 0) :
    height k ≤ 4^⌈z^2⌉₊ * (b*x^2*z^2) :=
  (Fringe.inside he he' (Shear.inner_pos s) hd hβ hδ (Belt.reaches s he he') hk).trans
    (edge s he hb h hz)

theorem cover (s : Zone x z) (hb : 3 ≤ b*z) : 3 ≤ 4^⌈z^4⌉₊ * (b*x^2*z^2) := by
  have hz := s.zpos
  have hx := s.pos
  have hb' := le_of_mul_le_mul_right (by linarith : 0*z ≤ b*z) hz
  have hi := le_mul_of_one_le_right (show 0 ≤ b*z by positivity) s.one
  have he : 3*x^4 ≤ b*x^2*z^2 := by
    have hh := pow_le_pow_of_le_one hx.le s.tiny (by decide : 2 ≤ 4)
    linarith only [hh,mul_le_mul_of_nonneg_right (hb.trans hi) (sq_nonneg x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [reach s]

theorem thin (s : Zone x z) (hb : b < z) : b*x^2*z^2 < Ascent.inner x z := by
  have hx := s.pos
  have hz := s.zpos
  have hi := hb.trans_le (le_self_pow₀ s.one (by decide : 20 ≠ 0))
  rw [Ascent.inner]
  linarith only [mul_lt_mul_of_pos_right hi (by positivity : 0 < x^2*z^2)]

end Patchwork
end Moat
