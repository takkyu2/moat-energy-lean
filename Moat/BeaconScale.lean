module

public import Moat.BeaconGive

/-! # Choosing the annular penalty and the first spatial scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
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
def fee (I : Type) [Fintype I] (d : ℝ) := Mirror.fee I d*rowCost

theorem choose (I : Type) [Fintype I] [Nonempty I] (hd : 1 < d) (ha : 0 < a) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ ∀ Λ : ℝ, 0 < Λ →
      ∀ᶠ R : ℝ in 𝓝[>] 0, fee I d * (R*Λ) + 1/β^2 ≤ a^2 := by
  have hc := mul_pos (Mirror.fee_pos I hd) rowCost_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_price (a:=1)
    (by positivity : 0 < a^2/2)] with β hβ h
  have h₁ := zero_lt_one.trans_le hβ
  refine ⟨h₁,fun Λ hΛ => ?_⟩
  have h₂ : 1/β^2 ≤ a^2/2 := (div_le_iff₀ (by positivity)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hβ (by decide)) (by positivity)))
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : 0 < fee I d := hc
  filter_upwards [hi.eventually_lt_const (by positivity : 0 < a^2/2/(fee I d*Λ))] with R hr
  have hz : R*(fee I d*Λ) < a^2/2 := (lt_div_iff₀ (by positivity)).mp hr
  linarith only [hz,h₂]

theorem small (p : Zone x z) (hd : 1 < d) (hm : 0 < m)
    (hf : Mirror.fee I d*(area g/volume L) ≤ m) (hβ : 0 < β)
    {Λ R : ℝ} (ha : 0 < a) (h : Frame r Z)
    (hr : r = R*x^2*z^2) (hu : u = Λ*Ascent.width x z)
    (hu₀ : 0 < u) (hu' : u ≤ 1/100) (hur : u ≤ 14*r) (ht : t ≤ u) (hl : 1 ≤ u*L)
    (hR : fee I d * (R*Λ) + 1/β^2 ≤ a^2)
    (i j l n : I) (θ : ℝ) (Q : Bool → J → Site L → ℝ) :
    let U := supplement d x z i j l n Z θ t u β Q g (pow_pos p.pos 4) hm
    (∀ o y, idle d (U o y)) ∧ ∀ o y v, ‖U o y v‖ ≤ a*‖v‖ := by
  obtain ⟨hi,hb⟩ := safe hd (pow_pos p.pos 4) hm hf hβ h hu₀ hu' hur ht hl i j l n θ z Q
  refine ⟨hi,fun o y v => le_of_sq_le_sq ((hb o y v).trans ?_) (by positivity)⟩
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hx := p.pos
  have hz := p.zpos
  convert hR using 1
  rw [hr,hu,Ascent.width,fee]
  field_simp

end Beacon
end Moat
