module

public import Moat.ReceiverView

/-! # Local cost and simultaneous global budget for the two channels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}
open Moat.Valve
variable {f₁ : K → Site L → ℝ} {f₂ : H → Site L → ℝ}
variable {W₀ : Mirror.Test I L}
variable {hx : 0 < x^4} {hg : 0 < g}

structure Palette (i o j l : I) : Prop where
  left : i ≠ o
  right : i ≠ j
  seed : l ≠ i
  first : l ≠ o
  second : l ≠ j

theorem four : Palette (0 : Fin 4) 1 2 3 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem seed_size (hr : 1 < r) (ht : fee I r * (area f/volume L) ≤ g)
    (l : I) (y : Site L) : weight (privateMode r l (packet f y)) ≤ g := by
  rw [private_weight hr]
  exact (mul_le_mul_of_nonneg_left (packet_weight f y) (fee_pos I hr).le).trans ht

theorem prime_bound (hr : 1 < r) (h : Palette i o j l)
    (hp : disjoint p₀) (ht : fee I r * (area f/volume L) ≤ g)
    (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g) (z : ℝ)
    (b : Bool) (y : Site L) (v : Wave (Space I (Site L))) :
    ‖prime r x z i o j l p₀ e F f hx hg b y v‖ ≤ 1*‖v‖ := by
  rw [one_mul]
  have ha := apart_extra h.left h.right r (x*z) p₀ e F y
  have hb := contraction ha hx (start r l f hg y v)
  exact (axis_le hr hp i _ b y v).trans (hb.trans
    (le_of_sq_le_sq (Record.seed_bound (seed_size hr ht l y) hg v) (norm_nonneg _)))

theorem joint_point (hr : 1 < r) (h : Palette i o j l)
    (ht : fee I r * (area f/volume L) ≤ g)
    (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g) (z : ℝ)
    (y : Site L) (v : Wave (Space I (Site L))) :
    4*x^4*(‖∑ b, prime r x z i o j l p₀ e F f hx hg b y v‖^2 +
      x^4*(∑ k, ‖bank r x z i o j l p₀ e F f hx hg y k v‖^2)) ≤
    x^4*‖v‖^2 + localMass (port r i p₀ y) v +
      localMass (extra r o j (x*z) e (bothAxes F) y) v := by
  have ha := apart_extra h.left h.right r (x*z) p₀ e F y
  have hq := apart_extra h.first h.second r (x*z) (fun _ : Unit => f) e F y
  have hf := seed_size hr ht l y
  rw [prime,view_sum]
  refine (Valve.joint ha hx (start r l f hg y v)).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Record.seed_bound hf hg v) hx.le)
    (seed_through hf hg (fun k => Mirror.separate h.seed _ _ _) v))
    (seed_through hf hg (hq ()) v)

theorem extra_sum (hr : 1 < r) (o j : I) (s : ℝ) (e : E → Site L → ℝ)
    (F : Bool → H → Site L → ℝ) (ψ : Wave (Site L)) :
    (∑ y, localMass (extra r o j s e (bothAxes F) y) (record I r ψ)) =
      (∑ k, Spectral.mass ψ (e k)) + s^2*∑ k, Spectral.mass ψ (bothAxes F k) := by
  simp only [extra,mass_join,scale_mass,sum_add_distrib,←mul_sum,mass_pull hr]

theorem shared (hr : 1 < r) (h : Palette i o j l)
    (ht : fee I r * (area f/volume L) ≤ g)
    (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g) (z : ℝ) (hv : ‖ψ‖ = 1) :
    4*x^4*(Ray.quota r (prime r x z i o j l p₀ e F f hx hg) ψ +
      x^4*Relay.energy r (bank r x z i o j l p₀ e F f hx hg) ψ) ≤
    x^4*volume L + (∑ k, Spectral.mass ψ (p₀ k)) +
      ((∑ k, Spectral.mass ψ (e k)) + (x*z)^2*∑ k, Spectral.mass ψ (bothAxes F k)) := by
  have he := sum_le_sum (s:=univ) fun y _ => joint_point hr h ht p₀ e F hx hg z y (record I r ψ)
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,mass_pull hr,
    extra_sum hr,preserve I hr,hv,one_pow,mul_one,sum_const,card_univ,card_site,
    nsmul_eq_mul,Nat.cast_pow,mul_comm ((L:ℝ)^2)] at he
  exact he

end Receiver
end Moat
