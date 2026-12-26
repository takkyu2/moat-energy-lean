module

public import Moat.ThicketSmall
public import Moat.VaneSplit
public import Moat.OrbitSquares

/-! # A reflected private packet for a smoothed total filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bower
open Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Aperture Moat.Cloud Moat.Across Moat.Spectral Moat.Pane
variable {Z Y W : Finset (Site L)} {s ε b a τ β h m w u : ℝ}
    {f g p₀ χ : Site L → ℝ} {N n : ℕ} {ψ : Wave (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i j l : I}
    {U : J → Site L → ℝ}
open Moat.Mirror Moat.Dual Moat.Record Moat.Receiver Moat.Localized
variable {T : Mirror.Test I L} {T₀ : Bool → Mirror.Test I L}
    {Q : Site L → Site L → ℝ} {y : Site L} {c : ℝ}
variable {X : Finset (Site L)}
open Moat.Tray

def back (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (g : Site L → ℝ) (i k : Site L) :=
  ∑ v, Reed.back Z Y W g (i+v) k * distribution X n v

theorem split (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (f g : Site L → ℝ) (k l : Site L) :
    Vane.window X n Z Y W (k+l)*f k*g l =
      ∑ i, Screen.front Z f i k * back X n Z Y W g i l := by
  simp only [Vane.window,integrate,back,sum_mul,mul_sum]
  rw [sum_comm (f:=fun i v => Screen.front Z f i k * (Reed.back Z Y W g (i+v) l *
    distribution X n v))]
  refine sum_congr rfl fun v _ => ?_
  have hh := Reed.split Z Y W f (fun _ => g l) k (l+v)
  rw [←add_assoc] at hh
  rw [show ∀ a b c d : ℝ, a*b*c*d = (b*c*d)*a by intros;ring,hh,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Reed.back,add_right_comm l v i,add_assoc l i v]
  ring

theorem square (hx : 0 < (X.card:ℝ)) (n : ℕ)
    (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (g : Site L → ℝ) (k : Site L) :
    ∑ i, (back X n Z Y W g i k)^2 ≤ B*(g k)^2 := by
  refine (sum_le_sum fun i _ => Orbit.jensen (nonnegative X n) (probability hx n).le
    (fun v => Reed.back Z Y W g (i+v) k)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g:=fun v => B*(g k)^2*distribution X n v) ?_).trans_eq ?_
  · intro v _
    rw [←sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nonnegative ..)
    exact (Equiv.sum_comp (Equiv.addRight v) (fun i => (Reed.back Z Y W g i k)^2)).trans_le
      (Reed.square hz hy hw g k)
  rw [←mul_sum,probability hx,mul_one]

theorem area_le (hx : 0 < (X.card:ℝ)) (n : ℕ)
    (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (g : Site L → ℝ) :
    ∑ i, area (back X n Z Y W g i) ≤ B*area g := by
  unfold area
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => square hx n hz hy hw _ _

end Bower
end Moat
