module

public import Moat.AegisRecord

/-! # Sharp joint budget for both parts of the protected record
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

variable [Nonempty I]

theorem joint_point (hr : 1 < r) (h : Colors i o j l m n)
    (ht : fee I r * (area f/𝑉) ≤ c) (ha : 0 < a) (hc : 0 < c)
    (d s : ℝ) (P : Bool × K → Site L → ℝ) (e : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (S : Finset (Site L))
    (y : Site L) (v : Wave (Space I (Site L))) :
    4*a*(‖∑ b, front d r s i o j l m n P e Q f S ha hc b y v‖^2 +
      a*(∑ k, ‖rear d r s i o j l m n P e Q f S ha hc y k v‖^2)) ≤
    a*‖v‖^2 + localMass (port r i P y) v +
      localMass (reserve d a r s o j m n e Q S y) v := by
  have hp := separated h.left h.right h.mi h.ni d a r s P e Q S y
  have hq := separated h.first h.second h.ml h.nl d a r s (fun _ : Unit => f) e Q S y
  have hf := seed_size hr ht l y
  rw [front,view_sum]
  refine (Valve.joint hp ha (start r l f hc y v)).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Record.seed_bound hf hc v) ha.le)
    (seed_through hf hc (fun k => Mirror.separate h.seed _ _ _) v))
    (seed_through hf hc (hq ()) v)

theorem budget (hr : 1 < r) (h : Colors i o j l m n)
    (ht : fee I r * (area f/𝑉) ≤ c) (hd : 0 < d) (hl : 1 ≤ d*L)
    (ha : 0 < a) (hc : 0 < c) (s : ℝ) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (S : Finset (Site L))
    (hv : ‖ψ‖ = 1) :
    4*a*(Ray.quota r (front d r s i o j l m n P e Q f S ha hc) ψ +
      a*Relay.energy r (rear d r s i o j l m n P e Q f S ha hc) ψ) ≤
    a*𝑉 + (∑ k, Spectral.mass ψ (P k)) +
    (((∑ k, Spectral.mass ψ (e k)) + s^2*∑ k, Spectral.mass ψ (bothAxes Q k)) +
      a*((102*d*L)^2*Spectral.occ ψ (univ \ S))) := by
  have he := sum_le_sum (s:=univ) fun y _ =>
    joint_point hr h ht ha hc d s P e Q S y (record I r ψ)
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,mass_pull hr,
    preserve I hr,hv,one_pow,mul_one,sum_const,card_univ,card_site,
    nsmul_eq_mul,Nat.cast_pow,mul_comm ((L:ℝ)^2)] at he
  exact he.trans (add_le_add le_rfl (reserved_mass hr hd hl ha o j m n s e Q S ψ))

theorem bounded (hr : 1 < r) (h : Colors i o j l m n) (hp : disjoint P)
    (ht : fee I r * (area f/𝑉) ≤ c) (ha : 0 < a) (hc : 0 < c)
    (d s : ℝ) (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (S : Finset (Site L))
    (b : Bool) (y : Site L) (v : Wave (Space I (Site L))) :
    ‖front d r s i o j l m n P e Q f S ha hc b y v‖ ≤ ‖v‖ := by
  have hp' := separated h.left h.right h.mi h.ni d a r s P e Q S y
  have hh := Valve.contraction hp' ha (start r l f hc y v)
  exact (axis_le hr hp i _ b y v).trans (hh.trans
    (le_of_sq_le_sq (Record.seed_bound (seed_size hr ht l y) hc v) (norm_nonneg _)))

end Aegis
end Moat
