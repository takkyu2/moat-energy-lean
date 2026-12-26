module

public import Moat.GroveDirect

/-! # The single normal term summed over a contracted list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
  {a b d t r B C D σ α R e : ℝ} {ψ : Wave (Site L)} {S : Finset (Site L)}
  {P k p q : Site L} {V : J → Mirror.Test I L}
  {A : Symbol L J} {F : Site L → Site L → Wave (Space I (Site L))}
  {U : Input L J (Wave (Space I (Site L)))}
local notation "𝑉" => volume L

variable {G : ℝ}

theorem raw_le (hr : 1 < r) (hψ : ‖ψ‖ = 1)
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) :
    raw (Stem.input r V ψ) ≤ G*𝑉 := by
  have he := sum_le_sum (s:=univ) (fun y _ => hV y (record I r ψ))
  simpa only [raw,Stem.input,preserve I hr,hψ,one_pow,mul_one,sum_const,card_univ,card_site,
    nsmul_eq_mul,Nat.cast_pow,volume,mul_comm] using he

theorem single_le (hr : 1 < r) (hd : 0 < d) (hl : 1 ≤ d*L)
    (hG : 0 ≤ G) (hi : ∀ j y, idle r (V j y))
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    single d (Aegis.main I r S) (Stem.input r V ψ) ≤ G*((102*d*L)^2*Spectral.occ ψ (univ \ S)) := by
  rw [←Aegis.main_local (I:=I) hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Aegis.average hd hl (Aegis.main I r S) (record I r ψ)) hG)
  rw [single,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [LocalTest.localMass,Stem.input,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  have h (j : J) := Aegis.through_crop (T:=V j) (H:=(Aegis.main I r S))
    (fun u p => hi j u _ (Aegis.main_outside r S p)) d y z (record I r ψ)
  simp_rw [h]
  exact hV y _

def normCost (r B G d : ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) :=
  r*(B*(G*𝑉)) + 6*r^2*(4^6*B*(G*((102*d*L)^2*Spectral.occ ψ (univ \ S))))

theorem list (hr : 1 < r) (hd : 0 < d) (hl : 1 ≤ d*L)
    (hA : Regular d B 6 A) (hf : build A (Stem.input r V ψ) = pad F)
    (hF : ∀ k p, F k p ≠ 0 → p ∉ S) (hψ : ‖ψ‖ = 1)
    (hG : 0 ≤ G) (hi : ∀ j y, idle r (V j y))
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) :
    |Skein.direct r F ψ| ≤ √(normCost r B G d S ψ)*√(Moat.kinetic ψ) := by
  refine (one hr hd hA hf hF ψ).trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (sqrt_nonneg _))
  have hh : 0 < r := by linarith
  have hB := hA.nonneg
  unfold normCost
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (raw_le hr hψ hV) hB) hh.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (single_le hr hd hl hG hi hV S ψ)
      (by positivity)) (by positivity))

end Grove
end Moat
