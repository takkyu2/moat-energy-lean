module

public import Moat.DillBlend
public import Moat.DillSelect

/-! # Recovery of the intended coefficient on a narrow cell of the measured state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

local notation "𝑫" => Offset.location
local notation "𝒄" => (C*w)

variable {α B R : ℝ}
local notation "𝒊" => Hyssop.sign o m
local notation "𝑹" => Balsa.spin L o (Hyssop.sign o m)

open Moat.Tray
variable {X : Finset (Site L)} {n : ℕ} {d : ℝ} {f : Site L → Site L → ℝ}
local notation "𝛥" => (2*(n:ℝ)*r)
local notation "𝑿" => (Cloud.part L r)

local notation "𝒟" => (blend X n (raw C w θ β o m))
local notation "𝒮" => (sample w β o (Hyssop.sign o ζ))

theorem orientation (hL : 4 ∣ L) (hs : Scale x L α B w) (hx : 4*x^350 ≤ 1/8)
    (hz : height ζ ≤ w) (hj : jac o ζ ≤ x^360) (hm : gap m ζ ≤ 1/4) :
    Hyssop.sign o m = Hyssop.sign o ζ := by
  have hp := Tansy.sign hL ((Cove.close hL (Hyssop.close hs hz hj)).trans hx) hm
  have hv : 0 ≤ Tansy.side o (Hyssop.sign o m) m := (Balsa.signed o m).choose_spec
  by_contra h
  have he : Hyssop.sign o m = !(Hyssop.sign o ζ) := by
    revert h
    cases Hyssop.sign o m <;> cases Hyssop.sign o ζ <;> simp
  rw [he,Tansy.opposite] at hv
  exact hp.not_ge (neg_nonneg.mp hv)

theorem estimate (hL : 4 ∣ L) (hs : Scale x L α B w) (h : Tame C β)
    (hx : 4*x^350 ≤ 1/8) (hw : C*w ≤ 1/16) (hθ : θ ≤ x^360)
    (hz : height ζ ≤ τ*w) (hj : jac o ζ ≤ θ/2)
    (hδ : 14*(δ*w) ≤ θ/2) (ht : τ*w+14*(δ*w) ≤ w/(16*C))
    (hW : Pane.Frame (δ*w) W) (hv : Axial.entry W m ζ ≠ 0)
    (hX : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (he : 4*𝛥 + 28*(δ*w) ≤ 1/16) (k u : 𝑲) :
    |𝒟 k u-𝒮 (k-ζ) u| ≤ C*(12*(4*𝛥+28*(δ*w))/w) := by
  obtain ⟨hm,hg⟩ := choose hz hj hδ ht hW hv
  have h₁ := (gap_nonneg ..).trans hg
  have h₂ := (gap_nonneg ..).trans (hr _ (Classical.choose_spec
    (card_pos.mp (by exact_mod_cast hX : 0 < X.card))))
  have h₃ : 0 ≤ 𝛥 := by positivity
  have hz' : height ζ ≤ w := by
    linarith only [hz,ht,h₁,div_le_self hs.width.le (by linarith only [h.one] : 1 ≤ 16*C)]
  have hf := orientation hL hs hx hz' (show jac o ζ ≤ x^360 by linarith only [hj,hδ,h₁,hθ])
    (show gap m ζ ≤ 1/4 by linarith only [hg,he,h₃])
  refine near hX hr fun l j hl hp => ?_
  rw [raw,ite_eq_left hm,hf]
  exact change h hs.width hw he (by linarith only [move l k m ζ,hl,hg])
    (by linarith only [hp,h₃,h₁]) o (Hyssop.sign o ζ)

theorem bounded (h : Tame C β) (hx : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (n : ℕ) (w θ : ℝ) (o : Bool) (m k u : 𝑲) :
    |blend X n (raw C w θ β o m) k u| ≤ C := by
  refine bound hx hr (fun l j => ?_) _ _ _
  unfold raw
  split
  · exact h.bound _
  simpa using h.pos.le

end Dill
end Moat
