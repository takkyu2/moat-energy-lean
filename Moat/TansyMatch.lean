module

public import Moat.TansySign
public import Moat.OffsetCover

/-! # The mask is exact on the support of the limiting terminal profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


open Moat.Balsa
local notation "𝑺" => Duet.tip L
local notation "𝑹" => Balsa.spin L o i
variable {x α B : ℝ}

local notation "𝒇" => displacement X n w φ
local notation "𝒎" => mask X n σ
local notation "𝜂" => (C*(w⁻¹*(12*(2*𝛥))))
set_option exponentiation.threshold 5000


theorem lifted (hL : 4 ∣ L) (h : Ribbon.Scale x L α B w) (hd : Offset.Tame C φ)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hz : ‖land (𝑹 ζ)-LZ.Q‖ ≤ x^350)
    (ht : 2*C*(t+height ζ+4*x^350*(4*(C*w))) ≤ w)
    (he : P+q = ζ) (hv : raw w φ o i P ≠ 0) : t ≤ height q := by
  have h₁ := Offset.end_floor hL h hd hc hv
  have h₂ : w ≤ 2*C*height (𝑺+𝑹 (-P)) := by
    rw [Offset.height_eq h.width]
    linarith only [mul_le_mul_of_nonneg_left h₁ h.width.le]
  have h₃ := Cove.translate 𝑺 (𝑹 ζ) (𝑹 (-P))
  rw [Offset.tip_height hL,←map_add,show ζ + -P = q by rw [← he];abel,
    spin_height,spin_height,turn_zero,Cloud.gap_neg] at h₃
  have hx := h.pos
  have h₄ := mul_le_mul (Cove.close hL hz) (small h.width hd hw hv)
    (gap_nonneg _ _) (by positivity)
  have hp := zero_lt_one.trans_le hd.one
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*C)
  linarith only [ht,h₂,mul_le_mul_of_nonneg_left h₃ hp.le,mul_le_mul_of_nonneg_left h₄ hp.le]

theorem fix_mask (hL : 4 ∣ L) (h : Ribbon.Scale x L α B w) (hd : Offset.Tame C φ)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hz : ‖land (𝑹 ζ)-LZ.Q‖ ≤ x^350)
    (hz' : 4*x^350 ≤ 1/8) (hu' : 8*(C*w)+𝛥 ≤ 1/4)
    (ht : 2*C*(2*σ+𝛥+height ζ+4*x^350*(4*(C*w))) ≤ w)
    (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u) (he : P+q = ζ)
    (j : Bool) :
    raw w φ o j P * 𝒎 o j q = if j=i then raw w φ o i P else 0 := by
  by_cases hj : raw w φ o j P = 0
  · by_cases hji : j = i
    · subst j; simp [hj]
    simp [hj,hji]
  have hh : gap q ζ+𝛥 ≤ 1/4 := by
    have h₁ := Patchwork.shift_size (small h.width hd hw hj) q
    rw [←he,add_comm P q]
    linarith only [h₁,hu']
  have ha := Tansy.select (σ:=σ) hL hx hu ((Cove.close hL hz).trans hz') hh
  by_cases hji : j=i
  · subst j
    rw [ha.2 (lifted hL h hd hc hw hz ht he hj),mul_one,ite_eq_left rfl]
  have hn : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
  rw [ite_eq_right hji,hn,ha.1,mul_zero]

end Tansy
end Moat
