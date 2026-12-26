module

public import Moat.Spectral

/-! # Total momentum annihilates the on-site pair of every hard-core state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

abbrev Tag (L : ℕ) := Site L → Module.End ℂ (Wave (Bool × Site L))
def dyed (ψ : Wave (Site L)) := Color.split (Color.flat Bool) ψ
def leg (ψ : Wave (Site L)) (x k q : Site L) :=
  (plane k x * plane q x) • mode q (mode k ψ)
def atom (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :=
  ∑ x, (⟪T x (dyed ψ),dyed (leg ψ x k q)⟫_ℂ).re

theorem mode_comm (ψ : Wave (Site L)) (k q : Site L) :
    mode q (mode k ψ) = mode k (mode q ψ) :=
  lower_comm (fun x => conj (plane q x)) (fun x => conj (plane k x)) ψ

theorem atom_comm (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :
    atom ψ T k q = atom ψ T q k := by
  simp only [atom,leg,mode_comm ψ k q,mul_comm (plane k _) (plane q _)]

theorem leg_sum (ψ : Wave (Site L)) (x : Site L) :
    ∑ k, ∑ q, leg ψ x k q = ann x (ann x ψ) := by
  have e (v : Wave (Site L)) : ∑ k, plane k x • mode k v = ann x v :=
    (band_apply univ x v).symm.trans (band_total x v)
  simp only [leg,mul_smul,←smul_sum,e]
  conv => rhs;rw [←e ψ,map_sum]
  simp only [map_smul]

theorem plane_factor (x z k q : Site L) :
    plane (k+q) z * (plane k x * plane q x) =
      (L : ℂ)⁻¹ * (plane k (x+z) * plane q (x+z)) := by
  simp only [plane,phase_comm (k+q),phase_add,phase_comm z k,phase_comm z q]
  ring

theorem kill_multiplier {ψ : Wave (Site L)} (h : Fits .hard ψ)
    (U : Site L → ℂ) (x : Site L) : ∑ k, ∑ q, U (k+q) • leg ψ x k q = 0 := by
  have hx (k q : Site L) : U (k+q) • leg ψ x k q =
      ∑ z, ((L : ℂ)⁻¹ * fourier U z) • leg ψ (x+z) k q := by
    conv => lhs; rw [←synthesis U (k+q)]
    rw [sum_smul]
    refine sum_congr rfl fun z _ => ?_
    simp only [leg,smul_smul,smul_eq_mul]
    rw [plane_comm z,mul_right_comm,plane_factor,mul_right_comm]
  simp_rw [hx]
  conv => lhs;arg 2; ext k;rw [sum_comm]
  rw [sum_comm]
  simp only [←smul_sum,leg_sum,h.kill,smul_zero,sum_const_zero]

def bill (K W : Site L → Site L → ℝ) := ∑ k, ∑ q, W k q * K k q

theorem bill_sum (ψ : Wave (Site L)) (T : Tag L) (W : Site L → Site L → ℝ) :
    bill (atom ψ T) W =
      ∑ x, (⟪T x (dyed ψ),dyed (∑ k, ∑ q, (W k q : ℂ) • leg ψ x k q)⟫_ℂ).re := by
  simp only [bill,atom,dyed,map_sum,map_smul,inner_sum,inner_smul_right,Complex.re_sum,
    Complex.re_ofReal_mul,mul_sum]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem kill_bill {ψ : Wave (Site L)} (h : Fits .hard ψ) (T : Tag L) (U : Site L → ℝ) :
    bill (atom ψ T) (fun k q => U (k+q)) = 0 := by
  rw [bill_sum]
  simp only [kill_multiplier h (fun p => (U p : ℂ)),dyed,map_zero,inner_zero_right,Complex.zero_re,
    sum_const_zero]

def rank (f g : Site L → ℝ) (k q : Site L) := f k * g q

theorem double (ψ : Wave (Site L)) (f g : Site L → ℝ) (x : Site L) :
    lower (packet g x) (lower (packet f x) ψ) =
      ∑ k, ∑ q, (rank f g k q : ℂ) • leg ψ x k q := by
  rw [packet_apply f,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,packet_apply,smul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [rank,leg,Complex.ofReal_mul,smul_smul,mul_mul_mul_comm (f k : ℂ) (plane k x)]

theorem bill_rank (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :
    bill (atom ψ T) (rank f g) =
      ∑ x, (⟪T x (dyed ψ),dyed (lower (packet g x) (lower (packet f x) ψ))⟫_ℂ).re := by
  rw [bill_sum]
  simp_rw [double]

theorem probe_eq (ψ : Wave (Site L)) (T : Site L → I → J → Module.End ℂ (Wave (Bool × Site L)))
    (f : I → Site L → ℝ) (g : J → Site L → ℝ) :
    probe ψ (packets f) (packets g) T =
      ∑ i, ∑ j, bill (atom ψ (fun x => T x i j)) (rank (f i) (g j)) := by
  simp only [bill_rank,probe,packets,dyed]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end Spectral
end Moat
