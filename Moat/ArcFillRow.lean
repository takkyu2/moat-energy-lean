module

public import Moat.SliceReserved
public import Moat.SliceRadial
public import Moat.LoomDensity

/-! # Re-emitting the row with two distinguished legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ArcFill
open FourLeg Slice Chords
variable {Z D β ρ : ℝ}
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
def line (Q : Site L) (A : Array4 L ℝ) := face Q (back A)
def fill (Q : Site L) (A : Array4 L ℝ) (T : Duet.Kernel L) (k _ p q : Site L) :=
  line Q A k p * T k q

theorem line_eq (Q : Site L) (A : Array4 L ℝ) (k p : Site L) :
    line Q A k p = ∑ q, A k (rest Q q k p) p q := rfl

theorem nonempty (he : line Q A k p ≠ 0) :
    ∃ l q, k+l+p+q = Q ∧ A k l p q ≠ 0 := by
  rw [line_eq] at he
  by_contra! hh
  exact he (sum_eq_zero fun q _ => hh _ q (by unfold rest;abel))

theorem live (he : fill Q A T k l p q ≠ 0) :
    line Q A k p ≠ 0 ∧ T k q ≠ 0 := by
  rw [fill] at he
  exact ⟨left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem same (hs : ∀ k p, line Q A k p ≠ 0 → ∑ q, T k q = 1) :
    face Q (back A) = face Q (back (fill Q A T)) := by
  funext k p
  change line Q A k p = line Q (fill Q A T) k p
  rw [line_eq Q (fill Q A T)]
  simp only [fill,←mul_sum]
  by_cases he : line Q A k p = 0
  · rw [he,zero_mul]
  rw [hs k p he,mul_one]

theorem estimate (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → q ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) (k p : Site L) :
    line Q A k p ^ 2 ≤ C*𝑽 * ∑ q, A k (rest Q q k p) p q ^ 2 := by
  rw [line_eq]
  exact area (fun q he => hA k _ p q (by unfold rest;abel) he) hs

def law (β Z : ℝ) (f : Site L → ℝ) (k : Site L) := Loom.arcLaw (L:=L) β Z (f k)
def repair (Q : Site L) (β Z : ℝ) (f : Site L → ℝ) (A : Array4 L ℝ) :=
  fill Q A (law β Z f)

theorem law_bound (hz : LogShell.Constants β Z 256) (hL : 4 ∣ L) (hh : 0 < f k)
    (hm : 2*Atlas.step L*Z ≤ f k) (ht : Z^3*f k ≤ 1) :
    (∑ q, law β Z f k q) = 1 ∧ ∑ q, law β Z f k q^2 ≤ Z^2/𝑽/f k := by
  have he := Loom.arc_total hz hL hh hm ht
  exact ⟨he,Weave.prob_sq (Loom.arc_pos β Z (f k)) he (Loom.arc_cap hz hL hh hm ht)⟩

end ArcFill
end Moat
