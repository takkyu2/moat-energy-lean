module

public import Moat.ReceiverBudget

/-! # Explicit coefficient for the joint estimate before taking the density limit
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

def outlay (x z : ℝ) (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ)
    (F : Bool → H → Site L → ℝ) (ψ : Wave (Site L)) :=
  (x^4*volume L + (∑ k, Spectral.mass ψ (p₀ k)) +
    ((∑ k, Spectral.mass ψ (e k)) + (x*z)^2*∑ k, Spectral.mass ψ (bothAxes F k)))/(4*x^4)

def rate (r ε c A b : ℝ) := r^2*(1+9*ε)*(c*A)*b

theorem rate_bound (hr : 1 < r) (he : 0 < ε) (hc : 1 < c) (hA : 1 ≤ A) (hb : 0 ≤ b) :
    r*b ≤ rate r ε c A b := by
  have hr₀ := zero_lt_one.trans hr
  have h₁ := le_mul_of_one_le_right (sq_nonneg r)
    (show 1 ≤ 1+9*ε by linarith only [he])
  have h₂ : 1 ≤ c*A := hc.le.trans (le_mul_of_one_le_right (zero_lt_one.trans hc).le hA)
  exact mul_le_mul_of_nonneg_right
    (((le_self_pow₀ hr.le (by decide : 2 ≠ 0)).trans h₁).trans
      (le_mul_of_one_le_right (by positivity) h₂)) hb

theorem outlay_bound (hr : 1 < r) (he : 0 < ε) (hc : 1 < c) (hA : 1 ≤ A) (hb : 0 ≤ b)
    (h : Palette i o j l) (ht : fee I r * (area f/volume L) ≤ g)
    (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g) (z t : ℝ) (hv : ‖ψ‖ = 1) :
    let A₀ := prime r x z i o j l p₀ e F f hx hg
    let V := bank r x z i o j l p₀ e F f hx hg
    r*(b*Ray.quota r A₀ ψ) + t*volume L +
      (rate r ε c A b*(x^4*Relay.energy r V ψ) + t*volume L) ≤
      rate r ε c A b*outlay x z p₀ e F ψ + 2*t*volume L := by
  have hw := shared hr h ht p₀ e F hx hg z hv
  have hq : Ray.quota r (prime r x z i o j l p₀ e F f hx hg) ψ +
      x^4*Relay.energy r (bank r x z i o j l p₀ e F f hx hg) ψ ≤ outlay x z p₀ e F ψ :=
    (le_div_iff₀' (by positivity : 0 < 4*x^4)).mpr hw
  have hu := rate_bound hr he hc hA hb
  have h₀ := mul_nonneg (zero_lt_one.trans hr).le hb
  have hp := mul_le_mul_of_nonneg_left hq (h₀.trans hu)
  have hm := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ Ray.quota r (prime r x z i o j l p₀ e F f hx hg) ψ from
      sum_nonneg fun _ _ => sq_nonneg _)
  dsimp only
  linarith only [hp,hm]

end Receiver
end Moat
