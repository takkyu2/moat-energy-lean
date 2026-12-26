module

public import Moat.RovingRaise

/-! # Uniform shifted and unshifted bounds on the concrete first bank
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Roving
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
local notation "𝒵" => pieces L r
def outgoing (d : ℝ) (j : I) (Q : Bool → J → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (x y : Site L) (p : (Bool × K) × J) :=
  raise (port d j (Q p.1.1) x p.2) ∘ₗ V y p.1

theorem bound (p : Zone x z) (hd : 1 < d) (h : Frame r 𝒵) (hr : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q))
    (hb : 0 ≤ b) (hq : ∀ o, ∑ j, area (Q o j) ≤ b*Ascent.width x z*volume L)
    (hx : 0 < x^4) (hm : 0 < m) (hf : Mirror.fee I d*(area g/volume L) ≤ m)
    (i j l n : I) (F : Bool × K → Site L → ℝ) (u : E → Site L → ℝ)
    (y₀ y₁ : Site L) (v : Wave (Space I (Site L))) :
    let V := bank d x z i j l n F u (grid 𝒵 Q) g hx hm
    (‖brick 𝒵 y₀ y₁‖^4)^2*(∑ k, ‖outgoing d l Q V y₀ y₁ k v‖^2) ≤ cost I d b/(x^2*z^2)*‖v‖^2 := by
  intro V
  have hx' := p.pos
  have hz := p.zpos
  have hp := zero_lt_one.trans_le (cost_one hd hb I)
  rw [Fintype.sum_prod_type]
  have he := charged hd h hr hl hn (mul_nonneg hb p.width_pos.le) hq hx
    (by positivity : 0 < x*z) l (port d i F y₁) (port d j u y₁) y₀ y₁ (start d n g hm y₁ v)
  have hh : Axial.fee 1/(x*z)^2+Mirror.fee I d*(b*Ascent.width x z)/x^4 =
      cost I d b/(x^2*z^2) := by
    rw [cost,Ascent.width]
    field_simp
  dsimp only at he
  rw [hh] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using Receiver.seed_bound hd n hm hf y₁ v) (by positivity))

theorem same (p : Zone x z) (hd : 1 < d) (h : Frame r 𝒵) (hr : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q))
    (hb : 0 ≤ b) (hq : ∀ o, ∑ j, area (Q o j) ≤ b*Ascent.width x z*volume L)
    (hx : 0 < x^4) (hm : 0 < m) (hf : Mirror.fee I d*(area g/volume L) ≤ m)
    (i j l n : I) (F : Bool × K → Site L → ℝ) (u : E → Site L → ℝ)
    (y : Site L) (v : Wave (Space I (Site L))) :
    let V := bank d x z i j l n F u (grid 𝒵 Q) g hx hm
    (∑ k, ‖Relay.privateList d l (byAxis K Q) V y k v‖^2) ≤
      cost I d b/(x^2*z^2)*‖v‖^2 := by
  have he := bound p hd h hr hl hn hb hq hx hm hf i j l n F u y y v
  simp only [Valve.brick_self h.pos,norm_one,one_pow,one_mul] at he
  exact he

end Roving
end Moat
