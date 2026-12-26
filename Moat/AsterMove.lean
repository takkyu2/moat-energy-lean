module

public import Moat.AsterWindow

/-! # Displacement error of the full overlapping frame, summed over both window indices
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)}
local notation "𝑭" => Mirror.fee (Fin 9) a
local notation "𝑻" => Axial.clip Z θ t

def take (S Z : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) :=
  Linen.take (Rowan.low S) (window Z b θ o) z

def error (S Z : Finset 𝑲) (b θ t : ℝ) (o : Bool) (z : 𝑲) :=
  Sedge.discrepancy (take S Z b θ o z) (Axial.clip Z θ t) o (gain b o z)

def defect (e b h r : ℝ) := 2*(100*e^2/b)^2 + 16*(10^10*h/r)

theorem take_sq (hr : Frame r Z) (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (z k : 𝑲) :
    ∑ j, take S Z b θ o z j k ^ 2 ≤ 1 := by
  by_cases hk : k ∈ S
  · simp only [take,Linen.take,Rowan.low,ite_eq_left hk,one_mul]
    exact window_sq hr _ _ _ _
  simp [take,Linen.take,Rowan.low,hk]

theorem take_out (hk : k ∉ S) (Z : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) (j : 𝑱) :
    take S Z b θ o z j k = 0 := by simp [take,Linen.take,Rowan.low,hk]

theorem delta (hr : Frame r Z) (k l : 𝑲) {a b : ℝ} (ha : a^2 ≤ 1) :
    (∑ j, (a*Axial.pair Z j k - b*Axial.pair Z j l)^2) ≤
      2*(a-b)^2 + 8*(10^10*gap k l/r) := by
  calc
    _ ≤ ∑ j, (2*((a-b)^2 * Axial.pair Z j l ^ 2) +
        2*(Axial.pair Z j k - Axial.pair Z j l)^2) := by
      refine sum_le_sum fun j _ => ?_
      linarith only [sq_nonneg ((a-b)*Axial.pair Z j l -
        a*(Axial.pair Z j k - Axial.pair Z j l)),
        mul_le_mul_of_nonneg_right ha (sq_nonneg (Axial.pair Z j k-Axial.pair Z j l))]
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,double_sum hr,mul_one]
      linarith only [Avens.shift hr k l]

theorem row (hr : Frame r Z) (hb : 0 < b) (hθ : 0 < θ) (hθ' : θ ≤ 1/8)
    (he : 0 ≤ e) (he' : 40*e ≤ θ) (hd : d ≤ e^2)
    (hl : l ∈ edges L (16*e^2) d) (ht : l ∈ shell L t)
    (hz : gap z 0 ≤ h) (hh : h ≤ θ/8) (o : Bool) :
    ∑ j, error (edges L (16*e^2) d) Z b θ t o z j l ^ 2 ≤ defect e b h r := by
  simp only [error,Sedge.discrepancy,take,Linen.take,Rowan.low,ite_eq_left hl,one_mul,window,
    Axial.clip,Axial.list,←mul_assoc]
  have hm := mask_unit b θ o (l+z)
  refine (delta hr (l+z) l ((Screen.unit_sq hm.1 hm.2).trans hm.2)).trans ?_
  have hu := pow_le_pow_left₀ (abs_nonneg _) (shifted hb hθ hθ' he he' hd hl ht (hz.trans hh) o) 2
  rw [sq_abs] at hu
  have hw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((step l z).trans (mul_le_mul_of_nonneg_left hz (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 10^10)) hr.1.le
  unfold defect Axial.cap at *
  simp only [div_eq_mul_inv] at hu hw ⊢
  linarith only [hu,hw]

end Aster
end Moat
