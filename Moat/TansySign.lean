module

public import Moat.TansyEnd
public import Moat.CoveMixed

/-! # A smooth signed mode selector separated from the low strip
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


def side (o i : Bool) (q : Site L) := Chords.s (spin L o i q).1

def mark (σ : ℝ) (o i : Bool) (q : Site L) :=
  if 2*σ ≤ height q ∧ 0 ≤ side o i q then (1:ℝ) else 0

def mask (X : Finset (Site L)) (n : ℕ) (σ : ℝ) (o i : Bool) :=
  level X (mark σ o i) n

theorem soft (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L))
    (n : ℕ) (σ : ℝ) (o i : Bool) :
    Soft d 1 n (mask (Cloud.part L u) n σ o i) :=
  Tray.soften hu hu' hd hh (fun k => by unfold mark;split <;> norm_num) n

theorem unit (X : Finset (Site L)) (n : ℕ) (σ : ℝ) (o i : Bool) (q : Site L) :
    |mask X n σ o i q| ≤ 1 := by
  have h := Vane.level_unit (f:=mark σ o i) (by intro p; unfold mark; split <;> norm_num) X n q
  exact (abs_of_nonneg h.1).trans_le h.2

theorem floor (hu : ∀ k ∈ X, gap k 0 ≤ u) (hd : 𝛥 ≤ σ)
    (hv : mask X n σ o i q ≠ 0) : σ ≤ height q := by
  obtain ⟨k,hk,hv⟩ := Vane.level_at hu hv
  unfold mark at hv
  split at hv
  next h => linarith only [h.1,change_g k q,hk,hd]
  contradiction

theorem opposite (o i : Bool) (q : Site L) : side o (!i) q = -side o i q := by
  have he : Chords.s (-(turn o q)).1 = -Chords.s (turn o q).1 := by
    rw [←(Offset.neg_rep (Tiles.actual_rep (turn o q))).1.2,Prod.fst_neg,sin_neg,
      (Tiles.actual_rep _).1.2]
  cases i
  · exact he
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem move (o i : Bool) (p q : Site L) :
    |side o i p-side o i q| ≤ gap p q := by
  have he : |side o false p-side o false q| ≤ gap p q := by
    rw [←turn_gap o p q]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg _ _))
  cases i
  · exact he
  rw [show true = !false by rfl,opposite,opposite,neg_sub_neg,abs_sub_comm]
  exact he

theorem sign (hL : 4 ∣ L) (hz : gap 𝑺 (𝑹 ζ) ≤ 1/8) (hh : gap p ζ ≤ 1/4) :
    0 < side o i p := by
  have he : Chords.s 𝑺.1 = 1 := by rw [←(Tiles.tip hL).1.2];simp [LZ.Q]
  have h₁ : |1-side o i ζ| ≤ 1/8 := by
    nth_rw 1 [← he]
    refine le_trans ?_ hz
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg _ _))
  linarith only [abs_le.mp h₁,abs_le.mp (move o i p ζ),hh]

theorem select (hL : 4 ∣ L) (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u)
    (hz : gap 𝑺 (𝑹 ζ) ≤ 1/8) (hd : gap q ζ+𝛥 ≤ 1/4) :
    mask X n σ o (!i) q = 0 ∧
    (2*σ+𝛥 ≤ height q → mask X n σ o i q = 1) := by
  have hh (p : Site L) (hp : gap p q ≤ 𝛥) : 0 < side o i p :=
    sign hL hz (by linarith only [hd,hp,gap_tri p q ζ])
  constructor
  · refine level_same hx hu ?_
    intro p hp
    rw [mark,opposite,ite_eq_right (fun h => (not_le.mpr (hh p hp)) (neg_nonneg.mp h.2))]
  intro ht
  refine level_same hx hu ?_
  intro p hp
  rw [mark,ite_eq_left ⟨by linarith only [ht,change_g q p,hp,gap_comm p q],(hh p hp).le⟩]

end Tansy
end Moat
