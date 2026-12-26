module

public import Moat.PaneSparse

/-! # The symmetrized transverse packet and its vector norm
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


def raw (Z : Finset (Site L)) (f g : Site L → ℝ) (P q i : Site L) :=
  beam Z f g P i q + beam Z f g P i (P-q)

def scene (Z : Finset (Site L)) (f g : Site L → ℝ) (P q i : Site L) :=
  raw Z f g P q i / √(Z.card:ℝ)

def pair (Z : Finset (Site L)) (f g : Site L → ℝ) (k q i : Site L) :=
  f k * Screen.front Z g i q + f q * Screen.front Z g i k

omit [NeZero L] in
theorem pair_flip (Z : Finset (Site L)) (f g : Site L → ℝ) (k q i : Site L) :
    pair Z f g k q i = pair Z f g q k i := add_comm ..

omit [NeZero L] in
theorem scene_pair (Z : Finset (Site L)) (f g : Site L → ℝ) (P q i : Site L) :
    scene Z f g P q i = pair Z f g (P-q) q i := by
  simp only [scene,raw,beam,angular,sub_sub_cancel,pair,Screen.front,Pane.kernel]
  ring

theorem scene_sum (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g) (P q : Site L) :
    ∑ i, (scene Z f g P q i)^2 ≤ 4 := by
  simp_rw [scene_pair]
  have h (k l : Site L) : ∑ i, (f k * Screen.front Z g i l)^2 ≤ 1 := by
    simp only [mul_pow,←mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Screen.front_sq hz.admissible g l) (sq_nonneg _)) ?_
    rw [←mul_pow,←sq_abs,abs_mul]
    exact (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) 2).trans_eq (one_pow _)
  have h₁ := h (P-q) q
  have h₂ := h q (P-q)
  refine le_trans ?_ (show 2*(∑ i, (f (P-q)*Screen.front Z g i q)^2)+
    2*(∑ i, (f q*Screen.front Z g i (P-q))^2) ≤ 4 by linarith only [h₁,h₂])
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [pair]
    linarith only [sq_nonneg (f (P-q)*Screen.front Z g i q-f q*Screen.front Z g i (P-q))]

theorem Frame.raw_few (hz : Frame r Z) (f g : Site L → ℝ) (P q : Site L) :
    Few (8000000*Z.card) (raw Z f g P q) := by
  rw [show 8000000*(Z.card:ℝ)=4000000*Z.card+4000000*Z.card by ring]
  exact (hz.beams f g P q).sum (hz.beams f g P (P-q))

theorem raw_lip (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (P i k q : Site L) :
    |raw Z f g P k i-raw Z f g P q i| ≤ 5500*gap k q/r := by
  have h₁ := beam_lip hz hf hg P i q k
  have h₂ := beam_lip hz hf hg P i (P-q) (P-k)
  have h := back_gap P (P-k) q
  rw [sub_sub_cancel] at h
  rw [raw,raw,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hz.1.le

theorem scene_lip (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g) (P k q : Site L) :
    ∑ i, (scene Z f g P k i-scene Z f g P q i)^2 ≤
      10^15*(gap k q/r)^2 := by
  have he := ((hz.raw_few f g P k).sub (hz.raw_few f g P q)).squares
    (fun i => raw_lip hz hf hg P i k q)
  simp only [scene,←sub_div,div_pow,←sum_div,sq_sqrt (Nat.cast_nonneg _)]
  rw [div_le_iff₀ hz.pos]
  refine he.trans ?_
  rw [←div_pow,show 5500*gap k q/r = 5500*(gap k q/r) by ring]
  linarith only [show 0 ≤ Z.card * (gap k q/r)^2 by positivity]

end Pane
end Moat
