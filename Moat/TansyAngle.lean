module

public import Moat.TansyMatch

/-! # A transverse cutoff to separate the two diagonal charges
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

variable {a : ℝ}


def angular (σ a : ℝ) (o i : Bool) (q : Site L) :=
  if jac o q ≤ a/2 then mark σ o i q else 0

def screen (X : Finset (Site L)) (n : ℕ) (σ a : ℝ) (o i : Bool) :=
  level X (angular σ a o i) n

theorem soft_screen (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (n : ℕ) (σ a : ℝ) (o i : Bool) :
    Soft d 1 n (screen (Cloud.part L u) n σ a o i) :=
  Tray.soften hu hu' hd hh (fun k => by unfold angular mark;split_ifs <;> norm_num) n

theorem screen_unit (X : Finset (Site L)) (n : ℕ) (σ a : ℝ) (o i : Bool) (q : Site L) :
    |screen X n σ a o i q| ≤ 1 := by
  have h := Vane.level_unit (f:=angular σ a o i)
    (by intro p; unfold angular mark; split_ifs <;> norm_num) X n q
  exact (abs_of_nonneg h.1).trans_le h.2

theorem screen_live (hu : ∀ k ∈ X, gap k 0 ≤ u) (hd : 𝛥 ≤ σ) (ha : 𝛥 ≤ a/2)
    (hv : screen X n σ a o i q ≠ 0) : σ ≤ height q ∧ jac o q ≤ a := by
  obtain ⟨k,hk,hv⟩ := Vane.level_at hu hv
  unfold angular mark at hv
  split at hv
  next h =>
    split at hv
    next h₁ =>
      constructor
      · linarith only [h₁.1,change_g k q,hk,hd]
      linarith only [ha,h,hk,abs_le.mp (Coral.slide o k q)]
    contradiction
  contradiction

theorem fixed (hL : 4 ∣ L) (h : Ribbon.Scale x L α B w) (hd : Offset.Tame C φ)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hz : ‖land (𝑹 ζ)-LZ.Q‖ ≤ x^350)
    (hz' : 4*x^350 ≤ 1/8) (hu' : 8*(C*w)+𝛥 ≤ 1/4)
    (ht : 2*C*(2*σ+𝛥+height ζ+4*x^350*(4*(C*w))) ≤ w)
    (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u) (he : P+q = ζ)
    (ha : jac o ζ+8*(C*w)+𝛥 ≤ a/2) (j : Bool) :
    raw w φ o j P * screen X n σ a o j q = if j=i then raw w φ o i P else 0 := by
  rw [← fix_mask hL h hd hc hw hz hz' hu' ht hx hu he j]
  by_cases hj : raw w φ o j P = 0
  · rw [hj,zero_mul,zero_mul]
  congr 1
  refine Vane.level_congr hu ?_
  intro p hp
  have h₁ := Patchwork.shift_size (small h.width hd hw hj) q
  rw [add_comm q P,he] at h₁
  have hh : jac o p ≤ a/2 := by
    linarith only [ha,hp,h₁,gap_tri p q ζ,abs_le.mp (Coral.slide o p ζ)]
  exact ite_eq_left hh

theorem approx (hL : 4 ∣ L) (h : Ribbon.Scale x L α B w) (hd : Offset.Tame C φ)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hz : ‖land (𝑹 ζ)-LZ.Q‖ ≤ x^350)
    (hz' : 4*x^350 ≤ 1/8) (hu' : 8*(C*w)+𝛥 ≤ 1/4)
    (ht : 2*C*(2*σ+𝛥+height ζ+4*x^350*(4*(C*w))) ≤ w)
    (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u) (he : P+q = ζ)
    (ha : jac o ζ+8*(C*w)+𝛥 ≤ a/2) (j : Bool) :
    |𝒇 o j P * screen X n σ a o j q - if j=i then raw w φ o i P else 0| ≤ 𝜂 := by
  rw [← fixed hL h hd hc hw hz hz' hu' ht hx hu he ha j,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (screen_unit ..)).trans
    (Tansy.change h.width hd hw hx hu n o j P)

end Tansy
end Moat
