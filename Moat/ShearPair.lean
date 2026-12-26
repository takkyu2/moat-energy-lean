module

public import Moat.ShearBoth

/-! # Upper estimate for the full inverse two-particle sum on the finite square torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio


def factor (e : ℝ) := (1+126*e)*(1+2*e)^2

theorem pair
    (hδ : 0 < δ) (hT : δ ≤ T) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hB : B^2*T ≤ e)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hr : 0 < |s l.2|) (hr' : 10^8*T ≤ |s l.2|^2)
    (hb : 10^8 ≤ B * |s l.2|) (ha : |s k.2| ≤ |s l.2|/4) (hδ' : δ ≤ 1) :
    pairSum δ (k+l) ≤ factor e * log (11/δ) / (π * |s l.2|) + 1/T^2 := by
  let F : Site L → ℝ := model δ (s l.1) (s l.2)
  have h₁ : ∑ q, F (q-k) = ∑ q, F q := Equiv.sum_comp (Equiv.subRight k) F
  have h₂ : ∑ q, F (k+l-q-k) = ∑ q, F q :=
    (Equiv.sum_comp (Equiv.subLeft (k+l)) (fun q => F (q-k))).trans h₁
  have hd : 0 < Moat.volume L := volume_pos L
  have hx := sum_le_sum (s:=univ) fun q _ => cover hδ hT he he' hs hB hk hl hu hv hr hr' hb ha q
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,card_site,Nat.cast_pow,nsmul_eq_mul] at hx
  rw [pairSum]
  refine (div_le_div_of_nonneg_right hx hd.le).trans ?_
  change ((1+126*e) * ((∑ q, F (q-k)) + ∑ q, F (k+l-q-k)) +
    Moat.volume L * (1/T^2)) / Moat.volume L ≤ _
  rw [h₁,h₂,add_div,mul_div_cancel_left₀ _ hd.ne',mul_div_assoc,add_div]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (normalized hδ hδ' he he' hs (s l.1) (abs_pos.mp hr) (s_range _))
    (normalized hδ hδ' he he' hs (s l.1) (abs_pos.mp hr) (s_range _))) (by positivity))
    (le_of_eq ?_)) le_rfl
  rw [factor]
  ring

end Shear
end Moat
