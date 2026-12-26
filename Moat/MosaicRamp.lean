module

public import Moat.MosaicDrift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Smooth transition across periodic seams with a moving block label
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

def rate (R : ℕ) : ℝ := π/(2*R)

def depth (R : ℕ) (p : ZMod B) := min R (min p.val (B-p.val))

def angle (R : ℕ) (p : ZMod B) : ℝ := rate R * depth R p

def weight (R : ℕ) (p : ZMod B) (i : Bool) : ℝ :=
  if i then cos (angle R p) else sin (angle R p)

def inside (R : ℕ) (p : ZMod B) := R ≤ p.val ∧ p.val ≤ B-R

def disp (L R : ℕ) (p : ZMod B) (i : Bool) : ZMod L :=
  if i = true ∧ R < p.val then (p.val : ZMod L) - B else p.val

theorem rate_nonneg (R : ℕ) : 0 ≤ rate R := by unfold rate; positivity

omit [NeZero B] in
theorem unit (R : ℕ) (p : ZMod B) : ∑ i, weight R p i ^ 2 = 1 := by
  simp [weight]

omit [NeZero B] in
theorem size (R : ℕ) (p : ZMod B) (i : Bool) : |weight R p i| ≤ 1 := by
  cases i
  · exact abs_sin_le_one _
  · exact abs_cos_le_one _

omit [NeZero B] in
theorem middle (h : 0 < R) (hp : inside R p) (i : Bool) :
    weight R p i = if i = false then 1 else 0 := by
  obtain ⟨hl,hr⟩ := hp
  have hd : depth R p = R := by unfold depth; omega
  have ha : angle R p = π/2 := by
    rw [angle,hd,rate]; have : (0 : ℝ) < R := by positivity
    field_simp
  cases i <;> simp [weight,ha]

omit [NeZero B] in
theorem boundary (R : ℕ) (hp : p.val = 0) : weight R p false = 0 := by
  simp [weight,angle,depth,hp]

theorem advance (p : ZMod B) :
    (p+1).val = p.val + 1 ∨ ((p+1).val = 0 ∧ p.val+1 = B) := by
  have ht := ZMod.val_natCast B (p.val+1)
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at ht
  rw [ht]
  have := p.val_lt
  by_cases h : p.val+1 < B
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [show p.val+1 = B by omega, Nat.mod_self]
    exact ⟨rfl,rfl⟩

theorem slope (R : ℕ) (p : ZMod B) (i : Bool) :
    |weight R (p+1) i - weight R p i| ≤ rate R := by
  have h : |angle R (p+1) - angle R p| ≤ rate R := by
    rw [angle,angle,←mul_sub,abs_mul,abs_of_nonneg (rate_nonneg _)]
    apply mul_le_of_le_one_right (rate_nonneg _)
    apply abs_sub_le_iff.mpr
    have hu : depth R (p+1) ≤ depth R p + 1 := by
      unfold depth
      rcases advance p with he | he <;> omega
    have hv : depth R p ≤ depth R (p+1) + 1 := by
      unfold depth
      rcases advance p with he | he <;> omega
    exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast hu),
      sub_le_iff_le_add'.mpr (by exact_mod_cast hv)⟩
  cases i
  · exact (abs_sin_sub_sin_le ..).trans h
  · exact (abs_cos_sub_cos_le ..).trans h

omit [NeZero L] in
theorem carry (L : ℕ) (hr : 0 < R) (hb : 2*R ≤ B) (p : ZMod B) (i : Bool)
    (h₁ : weight R (p+1) i ≠ 0) (h₂ : weight R p i ≠ 0) :
    disp L R (p+1) i = disp L R p i + 1 := by
  rcases advance p with he|⟨he,hh⟩
  · cases i
    · simp [disp,he]
    by_cases hp : p.val = R
    · exact (h₂ (by rw [middle hr (show inside R p by unfold inside;omega)]; simp)).elim
    simp only [disp,he,Nat.cast_add,Nat.cast_one]
    by_cases hx : R < p.val
    · simp [hx,show R < p.val+1 by omega]; abel
    · simp [hx,show ¬ R < p.val+1 by omega]
  · cases i
    · exact (h₁ (boundary R he)).elim
    by_cases hp : p.val = R
    · exact (h₂ (by rw [middle hr (show inside R p by unfold inside;omega)]; simp)).elim
    have ht : (p.val : ZMod L) + 1 = B := by rw [← Nat.cast_one (R := ZMod L),←Nat.cast_add,hh]
    simp only [disp,he,show R < p.val by omega,←ht, Nat.cast_zero, and_self,
      ite_true,Nat.not_lt_zero,and_false,ite_false]
    abel

end Ramp
end Mosaic
end Moat
