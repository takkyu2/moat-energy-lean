module

public import Moat.SlantTrig

/-! # Radial and tangent sampling lengths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Atlas
variable {i j : ZMod L} {x y : ℝ}

structure FitsWidth (L : ℕ) (r : ℝ) (m : ℕ) : Prop where
  pos : 0 < r
  lim : r ≤ 1
  upper : 10^10*(m:ℝ) ≤ r*L
  lower : r*L ≤ 10^11*(m:ℝ)

omit [NeZero L] in
theorem fit (hr : 0 < r) (hr' : r ≤ 1) (hL : 10^11 ≤ r*L) :
    ∃ m, FitsWidth L r m := by
  let m := ⌊r*L/10^10⌋₊
  have ha : (m:ℝ) ≤ r*L/10^10 := Nat.floor_le (by positivity)
  have hb : r*L/10^10 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨m,hr,hr',by linarith,by linarith⟩

namespace FitsWidth

theorem count (h : FitsWidth L r m) : 0 < m := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  exact Nat.cast_pos.mp (show 0 < (m:ℝ) by linarith only [h.lower,mul_pos h.pos hl])

omit [NeZero L] in
theorem room (h : FitsWidth L r m) : 4*m ≤ L := by
  have hh := mul_le_mul_of_nonneg_right h.lim (Nat.cast_nonneg (α:=ℝ) L)
  exact_mod_cast show (4:ℝ)*m ≤ L by linarith only [h.upper,hh,Nat.cast_nonneg (α:=ℝ) L]

omit [NeZero L] in
theorem le (h : FitsWidth L r m) : m ≤ L := by linarith [h.room]

omit [NeZero L] in
theorem next (h : FitsWidth L r m) (hr : 4*r ≤ 1) : FitsWidth L (4*r) (4*m) := by
  refine ⟨by linarith [h.pos],hr,?_,?_⟩ <;> push_cast <;> linarith only [h.upper,h.lower]

theorem angle_le (h : FitsWidth L r m) : step L*m ≤ r/10^9 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [step,div_mul_eq_mul_div,div_le_div_iff₀ hl (by positivity)]
  linarith only [h.upper,mul_le_mul_of_nonneg_right Real.pi_le_four
    (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]

theorem cross_tiny (h : FitsWidth L r m) (hz : z ∈ cross L m) : Tiny (4*r) z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hv := (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) h.count).trans_le h.room
  have hh : (i:ℝ) ≤ 4 := by exact_mod_cast (mem_range.mp hi).le
  have he := step_pos L
  constructor
  · rw [abs_of_nonneg (angle_bounds _).1]
    change angle ((↑(i*m)):ZMod L) ≤ _
    rw [angle,ZMod.val_natCast_of_lt hv,Nat.cast_mul,
      show 2*π*(i*m/L) = (i:ℝ)*(step L*m) by rw [step];ring]
    exact (mul_le_mul hh h.angle_le (by positivity) (by norm_num)).trans
      (by linarith [h.pos])
  simp [offset,angle,h.pos.le]

end FitsWidth

end Slant
end Moat
