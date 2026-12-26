module

public import Moat.DillSample
public import Moat.TansyMatch

/-! # Choice of narrow centers and the transverse floor on their first leg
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

def slice (β : Transfer.Point → ℝ) (q : Momentum) (t : ℝ) (D : Momentum) :=
  β (D,q,t)

theorem tame_slice (h : Tame C β) (q : Momentum) (t : ℝ) :
    Offset.Tame C (slice β q t) where
  one := h.one
  bound _ := h.bound _
  change D v := by
    have hh := h.change (D,q,t) (v,q,t)
    have he : ‖((D,q,t) : Point) - (v,q,t)‖ = ‖D-v‖ := by
      rw [Prod.norm_def]
      simp
    rw [he] at hh
    exact hh
  support _ hp := (h.size hp).1
  apart _ hp := by
    rw [mul_comm]
    exact (div_le_iff₀ h.pos).mp (h.apart hp).1.1

def chosen (C w θ : ℝ) (o : Bool) (m : 𝑲) :=
  height m ≤ w/(16*C) ∧ jac o m ≤ θ

def raw (C w θ : ℝ) (β : Transfer.Point → ℝ) (o : Bool) (m k u : 𝑲) :=
  if chosen C w θ o m then sample w β o (Hyssop.sign o m) (k-m) u else 0

theorem used (hp : raw C w θ β o m k u ≠ 0) :
    chosen C w θ o m ∧ sample w β o 𝒊 (k-m) u ≠ 0 := by
  unfold raw at hp
  split at hp
  · exact ⟨by assumption,hp⟩
  contradiction

theorem high (hL : 4 ∣ L) (hs : Scale x L α B w) (h : Tame C β)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hθ : θ ≤ x^360)
    (hh : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hp : raw C w θ β o m k u ≠ 0) : w/(8*C) ≤ height k := by
  obtain ⟨⟨hm,hj⟩,hu⟩ := used hp
  have hm' : height m ≤ w :=
    hm.trans (div_le_self hs.width.le (by linarith only [h.one]))
  have hz := Hyssop.close hs hm' (hj.trans hθ)
  have ht := (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hm) le_rfl) (by linarith only [h.one] : 0 ≤ 2*C)).trans hh
  refine Tansy.lifted (P:=m-k) hL hs (tame_slice h (land (𝑹 u)) (radialIndex w (𝑹 u)))
    hc hw hz ht (sub_add_cancel m k) ?_
  rw [Tansy.raw,neg_sub]
  exact hu

theorem choose (hz : height ζ ≤ τ*w)
    (hj : jac o ζ ≤ θ/2) (hδ : 14*(δ*w) ≤ θ/2) (ht : τ*w+14*(δ*w) ≤ w/(16*C))
    (hW : Pane.Frame (δ*w) W) (hv : Axial.entry W m ζ ≠ 0) :
    chosen C w θ o m ∧ gap m ζ ≤ 14*(δ*w) := by
  have hh := (gap_comm m ζ).trans_le (Axial.live hW hv)
  exact ⟨⟨(change_g m ζ).trans ((add_le_add hz hh).trans ht),
    (perturb o ζ m).1.trans (by linarith only [hj,hδ,hh])⟩,hh⟩

end Dill
end Moat
