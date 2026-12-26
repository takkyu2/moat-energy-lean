module

public import Moat.RovingList

/-! # Normal ordering an outgoing creation at the displaced point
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
def cost (I : Type) [Fintype I] (d b : ℝ) :=
  Axial.fee 1+Mirror.fee I d*b

theorem cost_one (hd : 1 < d) (hb : 0 ≤ b) (I : Type) [Fintype I] [Nonempty I] :
    1 ≤ cost I d b :=
  (show 1 ≤ Axial.fee 1 by norm_num [Axial.fee,extent]).trans
    (le_add_of_nonneg_right (mul_nonneg (Mirror.fee_pos I hd).le hb))

local notation "𝒵" => pieces L r

theorem raised (hd : 1 < d) (h : Frame r 𝒵) (hr : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q))
    (hq : ∀ o, ∑ j, area (Q o j) ≤ b*volume L)
    (j : I) (o : Bool) (y₀ y₁ : Site L) (v : Wave (Space I (Site L))) :
    (‖brick 𝒵 y₀ y₁‖^4)^2*(∑ l, ‖raise (port d j (Q o) y₀ l) v‖^2) ≤
      Axial.fee 1*localMass (port d j (bothAxes (grid 𝒵 Q)) y₁) v +
      Mirror.fee I d*b*‖v‖^2 := by
  simp only [raise_norm_sq,sum_add_distrib,←sum_mul]
  rw [mul_add,←mul_assoc ((‖brick 𝒵 y₀ y₁‖^4)^2) (∑ _, weight _)]
  refine add_le_add (charge h hr hl hn d j o y₀ y₁ v)
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have ht : (‖brick 𝒵 y₀ y₁‖^4)^2 ≤ 1 := pow_le_one₀ (by positivity)
    (pow_le_one₀ (norm_nonneg _) (brick_le h.pos y₀ y₁))
  exact (mul_le_mul ht (Receiver.trace hd j (hq o) y₀) (sum_nonneg fun _ _ => weight_nonneg _)
    zero_le_one).trans_eq (one_mul _)

theorem charged (hd : 1 < d) (h : Frame r 𝒵) (hr : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q))
    (hb : 0 ≤ b) (hq : ∀ o, ∑ j, area (Q o j) ≤ b*volume L)
    (ha : 0 < a) (hs : 0 < s) (j : I)
    (G : Bool × K → Space I (Site L) → ℂ)
    (Y : E → Space I (Site L) → ℂ) (y₀ y₁ : Site L) (v : Wave (Space I (Site L))) :
    let D := Guard.join Y (scaled s (port d j (bothAxes (grid 𝒵 Q)) y₁))
    (‖brick 𝒵 y₀ y₁‖^4)^2*(∑ k, ∑ l, ‖raise (port d j (Q k.1) y₀ l) (arm G D ha k v)‖^2) ≤
      (Axial.fee 1/s^2+Mirror.fee I d*b/a)*‖v‖^2 := by
  intro D
  have hp := Mirror.fee_pos I hd
  have hf : 0 ≤ Axial.fee 1 := by norm_num [Axial.fee,extent]
  rw [mul_sum]
  refine (sum_le_sum (fun k _ => raised hd h hr hl hn hq j k.1 y₀ y₁ (arm G D ha k v))).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (protected_sum ha hs (Guard.right Y (scaled s (port d j (bothAxes (grid 𝒵 Q)) y₁)))
      G v) hf).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left (Receiver.limited G D ha v) (by positivity)).trans_eq (by ring))

end Roving
end Moat
