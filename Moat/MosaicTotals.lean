module

public import Moat.MosaicStrips

/-! # Density and coincidence estimates for a finite periodic array of blocks
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}

open Moat.Graft
variable {s r : Quad → I} {c d : Quad → ℝ} {z : ℂ} {ε : ℝ}

namespace Ramp
variable {R : ℕ} {p : ZMod B}

variable {ψ : Wave (Site B)} {m : Site B → ℂ}
    {A D P G H k v : ℝ}

def observed (R : ℕ) (h : B ∣ L) (m : Site B → ℂ) :=
  physical (tile R h).rows (fun x => m (proj h x))

def joint (L : ℕ) [NeZero L] (ψ : Wave (Site B)) := copies (Label (Site L)) ψ

omit [NeZero B] in
theorem normalized (L : ℕ) [NeZero L] (hu : ‖ψ‖ = 1) : ‖joint L ψ‖ = 1 :=
  copies_unit _ hu

theorem mass_range (R : ℕ) (h : B ∣ L) (hu : ‖ψ‖ = 1) (hm : ∀ p, ‖m p‖ = t)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (ht : 4*A ≤ t) :
    volume L * (t-4*A)^2 ≤ total (observed R h m) (joint L ψ) ∧
    total (observed R h m) (joint L ψ) ≤ volume L * (t+4*A)^2 := by
  have hd (x : Site L) : |‖observed R h m x (joint L ψ)‖ - t| ≤ 4*A := by
    have he := density hu ((tile R h).index x) (partition R h x) (proj h x) (m (proj h x))
    rw [hm] at he
    exact he.trans (mul_le_mul_of_nonneg_left (ha _) (by norm_num))
  have hc (k : ℝ) : volume L * k = ∑ _ : Site L, k := by simp [volume,sq]
  rw [hc,hc,total]
  constructor
  · exact sum_le_sum fun x _ => pow_le_pow_left₀ (sub_nonneg.mpr ht)
      (by linarith only [(abs_le.mp (hd x)).1]) 2
  · exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _)
      (by linarith only [(abs_le.mp (hd x)).2]) 2

def pairError (R B : ℕ) (t A D : ℝ) :=
  D^2 + fraction R B * (D + 16*A^2 + 10*t*A)^2

theorem double_le (hr : 0 < R) (h : B ∣ L) (hu : ‖ψ‖ = 1) (hm : ∀ p, ‖m p‖ = t)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hd : ∀ p, ‖coincide (m p) p ψ‖ ≤ D) :
    double (observed R h m) (joint L ψ) ≤ volume L * pairError R B t A D := by
  have ht : 0 ≤ t := (norm_nonneg (m 0)).trans_eq (hm _)
  refine collect_const R h _ (sq_nonneg D) (sq_nonneg _) ?_ ?_
  · intro x hx
    have he := contact_main (center hr h x hx) ((tile R h).index x) (proj h x) (m (proj h x)) ψ
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (congrArg norm he).le.trans ((port_norm hu _ _).le.trans (hd _))
  · intro x
    have he := contact_edge hu ((tile R h).index x) (partition R h x) (proj h x) (m (proj h x))
    rw [hm] at he
    exact pow_le_pow_left₀ (norm_nonneg _) (he.trans (add_le_add (add_le_add
      (hd _) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2)
        (by norm_num))) (mul_le_mul_of_nonneg_left (ha _) (by positivity)))) 2

end Ramp
end Mosaic
end Moat
