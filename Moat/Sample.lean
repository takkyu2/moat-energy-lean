module

public import Moat.Marks
public import Moat.Support

/-! # Recover the population of many spectral windows with one bounded family
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.LocalTest
variable {d : ℝ}

def sample (f : I → Site L → ℝ) (hd : 0 < d) : Family L I I :=
  fun x => test (copy true (packets f) x) (show 0 < 2*d by positivity)

def tracePair (ψ : Wave (Site L)) (T : Family L I J) (f : I → Site L → ℝ) (g : J → Site L → ℝ) :=
  ∑ i, ∑ j, bill (atom ψ (fun x => T x i j)) (rank (f i) (g j))

theorem free_sample (f : I → Site L → ℝ) (hd : 0 < d) (h : ∀ x, RowBound (packets f x) d) :
    Free (sample f hd) := by
  constructor
  · intro x φ
    rw [one_mul]
    have he : RowBound (copy true (packets f) x) (2*d) := by
      simpa only [Fintype.card_bool,Nat.cast_ofNat] using! row_color (h x) true
    exact test_bound he _ φ
  · intro x i j g φ
    apply test_comm
    exact fun l => Color.different _ (by decide : false ≠ true) _ _

theorem local_count {X : Type} [Fintype X] {f : I → X → ℂ}
    (h : RowBound f d) (hd : 0 < d) (ψ : Wave X) :
    (∑ i, ‖lower (f i) ψ‖^2) ≤
      2 * (∑ i, ∑ j, (⟪test f hd i j ψ,two f ψ i j⟫_ℂ).re) + 4*d*‖ψ‖^2 := by
  have he := sum_le_sum (s := univ) fun i _ => recover f d (resolve f hd ψ) i
  rw [sum_add_distrib,←mul_sum] at he
  have hh := he.trans (add_le_add le_rfl (debit_bound h hd (resolve f hd ψ)))
  simpa only [solution,E,test_apply] using hh

theorem sample_bound (f : I → Site L → ℝ) (hd : 0 < d)
    (h : ∀ x, RowBound (packets f x) d) {ψ : Wave (Site L)} (hu : ‖ψ‖ = 1) :
    ∑ i, mass ψ (f i) ≤
      2 * tracePair ψ (sample f hd) f f + 8*d * volume L := by
  have he (x : Site L) : RowBound (copy true (packets f) x) (2*d) := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using! row_color (h x) true
  have hh := sum_le_sum (s := univ) fun x _ =>
    local_count (he x) (show 0 < 2*d by positivity) (Color.split (Color.flat Bool) ψ)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,card_site] at hh
  simp only [two,copy,Color.flat_erase,Color.split_norm (Color.flat_valid Bool _),hu,
    one_pow,mul_one,Nat.cast_pow] at hh
  rw [tracePair,←probe_eq,←packet_D]
  unfold D probe sample volume
  exact hh.trans_eq (by ring)

end Spectral
end Moat
