module

public import Moat.PaneControl

/-! # Moving both points of an unordered transverse pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}


variable {k' q' : Site L}

theorem beam_move (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (k q k' q' i : Site L) :
    |beam Z f g (k+q) i q-beam Z f g (k'+q') i q'| ≤
      1100*(gap k k'+gap q q')/r := by
  simp only [beam,angular,add_sub_cancel_right]
  have h₁ : |f k*g q-f k'*g q'| ≤ 10*(gap k k'+gap q q')/r := by
    refine (abs_sub_le _ (f k'*g q) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans (hf.2.2 _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hf.bound _)).trans (hg.2.2 _ _))).trans_eq (by ring)
  have h₂ : |f k'*g q'| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (abs_sub_le _ (f k'*g q'*Pane.kernel Z (q-i)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (limits _ _)).trans h₁)
    ((mul_le_of_le_one_left (abs_nonneg _) h₂).trans (hz.lip _ _))).trans ?_
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ hz.1.le
  simp only [sub_eq_add_neg]
  linarith only [gap_shift q q' (-i),gap_nonneg k k',gap_nonneg q q']

theorem raw_move (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (k q k' q' i : Site L) :
    |raw Z f g (k+q) q i-raw Z f g (k'+q') q' i| ≤
      2200*(gap k k'+gap q q')/r := by
  simp only [raw,add_sub_cancel_right,add_sub_add_comm (beam _ _ _ _ _ _)]
  have hh := beam_move hz hf hg q k q' k' i
  rw [add_comm q k,add_comm q' k'] at hh
  exact (abs_add_le ..).trans ((add_le_add (beam_move hz hf hg k q k' q' i) hh).trans_eq
    (by ring))

theorem pair_move (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (k q k' q' : Site L) :
    ∑ i, (pair Z f g k q i-pair Z f g k' q' i)^2 ≤
      10^15*((gap k k'+gap q q')/r)^2 := by
  have he := ((hz.raw_few f g (k+q) q).sub (hz.raw_few f g (k'+q') q')).squares
    (fun i => raw_move hz hf hg k q k' q' i)
  have h (k q i : Site L) : pair Z f g k q i = raw Z f g (k+q) q i / √(Z.card:ℝ) := by
    simpa only [add_sub_cancel_right,scene] using (scene_pair Z f g (k+q) q i).symm
  simp only [h,←sub_div,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hz.pos]
  refine he.trans ?_
  rw [←div_pow,show 2200*(gap k k'+gap q q')/r = 2200*((gap k k'+gap q q')/r) by ring]
  linarith only [show 0 ≤ Z.card * ((gap k k'+gap q q')/r)^2 by positivity]

end Pane
end Moat
