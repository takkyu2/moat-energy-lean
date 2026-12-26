module

public import Moat.RelaySplit

/-! # Averaging the difference from the original rank-one packet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}

open Moat.Pane Moat.Cloud Moat.SpanPair
variable {S R Z Y : Finset (Site L)} {k q z i : Site L} {τ : ℝ}

variable {m : Site L → ℝ} {T : Family L Unit (Site L)} {w h : ℝ} {j : ℕ}


def both (f g : Site L → ℝ) (U V : I → Site L → ℝ) : VectorMask L Unit I :=
  fun _ i k q => f k*V i q + g q*U i k

theorem both_rect (M : Family L Unit I) (ψ : Wave (Site L))
    (f g : Site L → ℝ) (U V : I → Site L → ℝ) (S R : Finset (Site L)) :
    rect (bundle ψ M (both f g U V)) S R =
      line M ψ (cut S f) (fun i => cut R (V i)) +
      line M ψ (cut R g) (fun i => cut S (U i)) := by
  have he (i : I) :
      rect (paired ψ (fun x => M x () i) (both f g U V () i)) S R =
        Record.P ψ (fun x => M x () i) (cut S f) (cut R (V i)) +
        Record.P ψ (fun x => M x () i) (cut R g) (cut S (U i)) := by
    rw [Record.P_swap ψ _ (cut R g),Record.P,Record.P,←rect_bill,←rect_bill]
    simp only [rect,paired,both,rank,mul_comm (g _) (U i _),add_mul,sum_add_distrib]
  rw [rect_bundle,Fintype.sum_unique]
  unfold line
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _ => he i

theorem level_eq (T : Family L Unit (Site L)) (ψ : Wave (Site L)) (Z : Finset (Site L))
    (m g : Site L → ℝ) (t : ℝ) :
    level (bundle ψ T (Glide.source Z m g)) t =
      2*line T ψ (cut (shell L t) m) (fun i => cut (shell L t) (Screen.front Z g i)) := by
  rw [level,show Glide.source Z m g = both m m (Screen.front Z g) (Screen.front Z g)
      from funext fun _ => funext fun i => funext fun k => funext fun q => Glide.source_value Z m g i k q,
    both_rect,two_mul]

def delta (Z : Finset (Site L)) (m g : Site L → ℝ) (z : Site L) :=
  both (Relay.step m z) m (frontDiff Z g z) (Screen.front Z g)

omit [NeZero L] in
theorem average (hy : 0 < (Y.card:ℝ)) (Z : Finset (Site L)) (m g : Site L → ℝ) :
    Glide.source Z m g - smear Y (Glide.source Z m g) =
      fun u i k q => (∑ z ∈ Y, Relay.delta Z m g z u i k q)/Y.card := by
  funext u i k q
  change Glide.source Z m g () i k q - smear Y (Glide.source Z m g) () i k q = _
  simp only [smear_value,Glide.source_value,Pane.pair,Relay.delta,both,Relay.step,frontDiff,
    sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

theorem avg_bound {W : Site L → VectorMask L Unit I} (hy : 0 < (Y.card:ℝ))
    (h : ∀ z ∈ Y, |rect (bundle ψ M (W z)) S R| ≤ a) :
    |rect (bundle ψ M (fun u i k q => (∑ z ∈ Y, W z u i k q)/Y.card)) S R| ≤ a := by
  have hh : (∑ z ∈ Y, rect (bundle ψ M (W z)) S R) =
      ∑ k ∈ S, ∑ q ∈ R, ∑ u, ∑ i, ∑ z ∈ Y, W z u i k q * Spectral.atom ψ (fun x => M x u i) k q := by
    unfold rect bundle
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  simp only [rect,bundle,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [←hh,abs_div,abs_of_pos hy,div_le_iff₀ hy]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm]))

end Relay
end Moat
