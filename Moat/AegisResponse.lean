module

public import Moat.AegisAverage
public import Moat.TwillDominate
public import Moat.AxialCapture

/-! # Explicit signal price of the private weighted channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Cloud Moat.Pane Moat.Mirror Moat.Spectral Moat.Receiver Moat.LocalTest
variable {L : ℕ} [NeZero L] {S : Finset (Site L)}
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {i o j l m n : I} {a b c r d s θ t u : ℝ} {ψ : Wave (Site L)}
  {P : Bool × K → Site L → ℝ} {Q : Bool → J → Site L → ℝ}
  {e : E → Site L → ℝ} {f : Site L → ℝ}
  {G : Site L → Space I (Site L) → ℂ}
local notation "𝑉" => volume L

def price (L : ℕ) (d : ℝ) := 2^32*((102*d*L)^2*20000000^4)

theorem weighted_response (h : Frame r (pieces L r)) (hr : r ≤ 1/42) (hl : 20 ≤ r*L)
    (hd : 1/(r*L) ≤ d) (ha : 0 < a) (hf : ∀ y, Moat.weight (G y) ≤ a)
    (Q : Site L → Space I (Site L) → ℂ) (v : Wave (Space I (Site L))) :
    (∑ y, ∑ z, Valve.response (Axial.bin (pieces L r) G y) ha
      (Moat.lower (scaled (√a) (crop d y Q) z) (Moat.lower (G y) v))) ≤
      a*price L d*localMass Q v := by
  rw [sum_comm,localMass,mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hp := Twill.response_cost h hr hl hd ha hf z (Moat.lower (Q z) v)
  simp only [scaled,Guard.lower_scale,lower_crop,Valve.response_smul,sq_sqrt ha.le,
    sq_sqrt (Twill.mask_pos ..),lower_comm (Q z),←mul_sum,Axial.bin]
  refine (mul_le_mul_of_nonneg_left hp ha.le).trans_eq ?_
  unfold price
  ring

def ward (d a r : ℝ) (m n : I) (S : Finset (Site L)) (y : Site L) :=
  scaled (√a) (crop d y (twin r m n S))

def reserve (d a r s : ℝ) (o j m n : I) (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ)
    (S : Finset (Site L)) (y : Site L) :=
  Guard.join (extra r o j s e (bothAxes Q) y) (ward d a r m n S y)

omit [Fintype K] [Fintype E] [Fintype J] in
theorem separated (h₁ : i ≠ o) (h₂ : i ≠ j) (h₃ : m ≠ i) (h₄ : n ≠ i)
    (d a r s : ℝ) (P : K → Site L → ℝ) (e : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (S : Finset (Site L)) (y : Site L) :
    Valve.Apart (port r i P y) (reserve d a r s o j m n e Q S y) := by
  rintro k (l|z)
  · exact apart_extra h₁ h₂ r s P e Q y k l
  apply Record.orth_rev
  change overlap (ward d a r m n S y z) _ = 0
  rw [ward,scaled,Guard.overlap_scale,crop,Guard.overlap_scale,port,twin_apart h₃ h₄,
    mul_zero,mul_zero]

theorem reserved_mass [Nonempty I] (hr : 1 < r) (hd : 0 < d) (hl : 1 ≤ d*L) (ha : 0 < a)
    (o j m n : I) (s : ℝ) (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ)
    (S : Finset (Site L)) (ψ : Wave (Site L)) :
    (∑ y, localMass (reserve d a r s o j m n e Q S y) (record I r ψ)) ≤
      ((∑ k, Spectral.mass ψ (e k)) + s^2*∑ k, Spectral.mass ψ (bothAxes Q k)) +
        a*((102*d*L)^2*Spectral.occ ψ (univ \ S)) := by
  simp only [reserve,Guard.mass_join,ward,scale_mass,sq_sqrt ha.le,sum_add_distrib,←mul_sum,
    extra_sum hr]
  have hh := average hd hl (twin r m n S) (record I r ψ)
  have he : localMass (twin r m n S) (record I r ψ) = Spectral.occ ψ (univ \ S) := by
    simp only [localMass,twin_lower hr,preserve I hr,high_mass]
  rw [he] at hh
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ha.le)

end Aegis
end Moat
