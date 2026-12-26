module

public import Moat.Model

/-! # Three independent large parameters for the power comparisons
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L : ℕ} {x y f g r t v : ℝ}

/-- The independent factors are the spatial oversampling, the separation
of density and logarithms, and the square root of the corrected logarithm. -/
structure Rank where
  l : ℤ
  d : ℤ
  t : ℤ

namespace Rank
def zero : Rank := ⟨0,0,0⟩
def tick (i : ℤ) : Rank := ⟨0,0,i⟩
def inv (a : Rank) : Rank := ⟨-a.l,-a.d,-a.t⟩
def plus (a b : Rank) : Rank := ⟨a.l+b.l,a.d+b.d,a.t+b.t⟩
def mul (a : Rank) (n : ℕ) : Rank := ⟨a.l*n,a.d*n,a.t*n⟩
def join (a b : Rank) : Rank := ⟨max a.l b.l,max a.d b.d,max a.t b.t⟩
def floor (a : Rank) : Rank := ⟨a.l/2,a.d/2,a.t/2⟩
def ceil (a : Rank) : Rank := ⟨(a.l+1)/2,(a.d+1)/2,(a.t+1)/2⟩
def fits (a b : Rank) : Bool := decide (a.l ≤ b.l) && decide (a.d ≤ b.d) && decide (a.t ≤ b.t)
def pick (a b : Rank) : Rank := if a.fits b then b else a
end Rank

def depth : ℕ := 10000000000000000
def size : ℕ := 100000

def rad : Rank := ⟨0,-1,-(depth:ℤ)⟩
def box : Rank := ⟨1,size,(depth:ℤ)*size⟩

structure Base (L : ℕ) (x y : ℝ) : Prop where
  xpos : 0 < x
  large : 10^200 ≤ y
  thin : x*y^depth ≤ 1
  dense : 1 ≤ (L:ℝ)*x^size

def coarse (L : ℕ) (x : ℝ) := (L:ℝ)*x^size
def fine (x y : ℝ) := (x*y^depth)⁻¹

variable {a b c d : Rank}

namespace Base
variable (s : Base L x y)

def value (_s : Base L x y) (a : Rank) := coarse L x ^ a.l * fine x y ^ a.d * y ^ a.t

include s
theorem two : 2 ≤ y := (by norm_num : (2:ℝ) ≤ 10^200).trans s.large
theorem one : 1 ≤ y := one_le_two.trans s.two
theorem pos : 0 < y := zero_lt_one.trans_le s.one
theorem inv : 1 ≤ fine x y := one_le_inv₀ (by
  have := s.xpos
  have := s.pos
  positivity : 0 < x*y^depth) |>.mpr s.thin

theorem large₁ : 0 < coarse L x := zero_lt_one.trans_le s.dense
theorem large₂ : 0 < fine x y := zero_lt_one.trans_le s.inv
theorem value_pos (a : Rank) : 0 < s.value a := by
  have := s.large₁
  have := s.large₂
  have := s.pos
  unfold value
  positivity

theorem mono (hab : a.fits b) : s.value a ≤ s.value b := by
  simp only [Rank.fits,Bool.and_eq_true,decide_eq_true_eq] at hab
  have := s.large₁
  have := s.large₂
  have := s.pos
  unfold value
  exact mul_le_mul (mul_le_mul (zpow_le_zpow_right₀ s.dense hab.1.1)
    (zpow_le_zpow_right₀ s.inv hab.1.2) (by positivity) (by positivity))
    (zpow_le_zpow_right₀ s.one hab.2) (by positivity) (by positivity)

theorem value_zero : s.value Rank.zero = 1 := by simp [value,Rank.zero]
theorem value_tick (i : ℤ) : s.value (.tick i) = y^i := by simp [value,Rank.tick]
theorem value_plus (a b : Rank) : s.value (a.plus b) = s.value a*s.value b := by
  rw [value,value,value,Rank.plus]
  simp only [zpow_add₀ s.large₁.ne',zpow_add₀ s.large₂.ne',zpow_add₀ s.pos.ne']
  ring

theorem value_mul (a : Rank) (n : ℕ) : s.value (a.mul n) = (s.value a)^n := by
  simp only [value,Rank.mul,zpow_mul,zpow_natCast,mul_pow]

theorem value_inv (a : Rank) : s.value a.inv = (s.value a)⁻¹ := by
  simp only [value,Rank.inv,zpow_neg,mul_inv]

theorem value_rad : s.value rad = x := by
  have hx := s.xpos
  have hy := s.pos
  simp only [value,rad,fine,zpow_zero,one_mul,zpow_neg,zpow_one,inv_inv,zpow_natCast,
    mul_assoc,mul_inv_cancel₀ (pow_ne_zero depth hy.ne'),mul_one]

theorem value_box : s.value box = (L:ℝ) := by
  have hx := s.xpos
  have hy := s.pos
  simp only [value,box,coarse,fine,zpow_one,zpow_mul,zpow_natCast,inv_pow,mul_pow]
  field_simp
end Base

end Ruler
end Moat
