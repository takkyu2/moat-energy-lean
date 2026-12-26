module

public import Moat.AspenCubic

/-! # A second resolvent caps the third moment with no Gram loss
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aspen
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Verbena Moat.Myrtle
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {G : I → X → ℂ} {B : J → X → ℂ} {L : ℕ} [NeZero L] {a b d : ℝ}
set_option maxHeartbeats 700000


def shield (G : I → X → ℂ) (φ : Wave X) := resolve G one_pos (resolve G one_pos φ)

theorem scale_three (a : ℝ) (B : J → X → ℂ) (φ : Wave X) :
    thrice (scaled a B) φ = a^6*thrice B φ := by
  simp only [thrice,twice,scaled,lower_scale,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem capped (G : I → X → ℂ) (φ : Wave X) :
    thrice G (shield G φ) ≤ ‖φ‖^2 := by
  refine (cubic ..).trans ?_
  have hh := mass_charge G (occ G (shield G φ)) one_pos
  have he : denominator G 1 (occ G (shield G φ)) = occ G (resolve G one_pos φ) := by
    rw [show denominator G 1 (occ G (shield G φ)) =
      occ G (denominator G 1 (shield G φ)) by rw [denom_apply,denom_apply,map_add,map_smul]]
    rw [shield,solution]
  rw [one_mul,he] at hh
  have h := denom_square G (d:=1) (resolve G one_pos φ)
  rw [solution] at h
  linarith only [hh,h,mass_nonneg G (resolve G one_pos φ),sq_nonneg ‖resolve G one_pos φ‖]

theorem control (h : Included (scaled a B) G) (φ : Wave X) :
    a^2*localMass B (shield G φ) + a^4*twice B (shield G φ) +
      a^6*thrice B (shield G φ) ≤ 2*‖φ‖^2 := by
  rw [←scale_three]
  exact (add_le_add ((moments h _).trans (contract G φ))
    ((included h _).trans (capped G φ))).trans_eq (two_mul _).symm

theorem close (G : I → X → ℂ) (φ : Wave X) :
    ‖shield G φ-φ‖^2 ≤ 4*localMass G φ := by
  let v := resolve G one_pos φ
  have h : shield G φ-φ = resolve G one_pos (v-φ) + (v-φ) := by
    rw [map_sub,sub_add_sub_cancel]
    rfl
  rw [h]
  refine (Skein.add_le ..).trans ?_
  have he : ‖v-φ‖^2 ≤ localMass G φ := stable _ _
  linarith only [contract G (v-φ),he]

end Aspen
end Moat
