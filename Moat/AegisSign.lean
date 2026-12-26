module

public import Moat.AegisPull
public import Moat.MirrorIdle

/-! # Sign reversal on excluded momenta keeps the packet Gram matrix diagonal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

def sign (S : Finset (Site L)) (k : Site L) : ℝ := if k ∈ S then -1 else 1
def high (S : Finset (Site L)) (k : Site L) : ℝ := if k ∈ S then 0 else 1

theorem mixed_packet (f g : Site L → ℝ) (x y : Site L) :
    overlap (packet f x) (packet g y) =
      ∑ k, ((f k : ℂ) * plane k x) * conj ((g k : ℂ) * plane k y) := by
  unfold overlap packet
  simp only [map_sum,mul_sum,sum_mul,map_mul,starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [show ∀ k z, (f k : ℂ) * plane k x * conj (plane k z) *
    (conj (g j : ℂ) * conj (plane j y) * plane j z) =
    ((f k : ℂ) * plane k x * (conj (g j : ℂ) * conj (plane j y))) *
    (plane j z * conj (plane k z)) by intros;ring,←mul_sum,plane_orth']
  simp

theorem exact_packet {f : Site L → ℝ} (h : ∀ k, f k ^ 2 = 1) (x y : Site L) :
    overlap (packet f x) (packet f y) = if x = y then 1 else 0 := by
  rw [mixed_packet,←plane_orth]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,Complex.conj_ofReal]
  have hs : (f k:ℂ)^2 = 1 := by exact_mod_cast h k
  linear_combination plane k x * conj (plane k y) * hs

theorem full_gram (x y : Site L) :
    overlap (packet (fun _ => 1) x) (packet (fun _ => 1) y) =
      if x = y then 1 else 0 :=
  exact_packet (fun _ => one_pow _) x y

theorem sign_gram (S : Finset (Site L)) (x y : Site L) :
    overlap (packet (sign S) x) (packet (sign S) y) =
      if x = y then 1 else 0 := by
  exact exact_packet (fun k => by unfold sign;split <;> norm_num) x y

theorem split_packet (S : Finset (Site L)) (x : Site L) :
    scale (1/2) (packet (fun _ => 1) x + packet (sign S) x) = packet (high S) x := by
  funext y
  simp only [scale,Pi.add_apply,packet,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k ∈ S <;> simp [sign,high,h] <;> ring

theorem high_mass (ψ : Wave (Site L)) (S : Finset (Site L)) :
    (∑ x, ‖lower (packet (high S) x) ψ‖^2) = Spectral.occ ψ (univ \ S) := by
  rw [packet_mass,Spectral.mass,Spectral.occ]
  rw [show univ \ S = univ.filter (fun k => k ∉ S) by ext;simp,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S <;> simp [high,hk]

end Aegis
end Moat
