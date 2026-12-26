module

public import Moat.SieveGate

/-! # Axis-dependent weights with a regularized denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sill
open Moat.Chords Moat.Shear Moat.Spectral Moat.Plateau
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
variable {o : Bool} {i j : Site L} {w a u R H : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)

def toll (α : ℝ) (o : Bool) (k : Site L) : ℝ := 4*π*max α (jac o k)

def root (α : ℝ) (o : Bool) (k : Site L) : ℝ := √(toll α o k)

omit [NeZero L] in
theorem toll_pos (h : 0 < α) (o : Bool) (k : Site L) : 0 < toll α o k :=
  mul_pos (by positivity) (lt_of_lt_of_le h (le_max_left ..))

omit [NeZero L] in
theorem root_pos (h : 0 < α) (o : Bool) (k : Site L) : 0 < root α o k :=
  sqrt_pos.mpr (toll_pos h o k)

omit [NeZero L] in
theorem root_sq (h : 0 < α) (o : Bool) (k : Site L) : root α o k ^ 2 = toll α o k :=
  sq_sqrt (toll_pos h o k).le

omit [NeZero L] in
theorem root_le (h : α ≤ 1) (o : Bool) (k : Site L) : root α o k ≤ 4 := by
  have hi : jac o k ≤ 1 := s_range _
  exact sqrt_le_iff.mpr ⟨by norm_num,
    (mul_le_mul_of_nonneg_left (max_le h hi) (show 0 ≤ 4*π by positivity)).trans
      (by linarith only [pi_lt_four])⟩

theorem jac_neg (o : Bool) (k : Site L) : jac o (-k) = jac o k := by
  have he (x : ZMod L) : Chords.s (-x) = -Chords.s x := by
    have hh := trig_sum x (-x)
    rw [add_neg_cancel,show c (0:ZMod L) = 1 by simp [c,angle],
      show Chords.s (0:ZMod L) = 0 by simp [Chords.s,angle]] at hh
    linear_combination -Chords.s (-x) * cs x + Chords.s x * hh.1 - c x * hh.2
  rw [jac,jac,show (turn o (-k)).2 = -(turn o k).2 by cases o <;> rfl,he,abs_neg]

omit [NeZero L] in
theorem compare (he : 0 ≤ ε) (o : Bool) (hk : gap k q ≤ ε*α) :
    toll α o k ≤ (1+ε)*toll α o q := by
  have hi := le_max_left α (jac o q)
  have ha := mul_le_mul_of_nonneg_left hi he
  rw [toll,toll,mul_left_comm (1+ε) (4*π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx := (perturb o q k).1
  exact max_le (by linarith only [hi,ha,hk,gap_nonneg k q])
    (by linarith only [hx,le_max_right α (jac o q),hk,ha])

theorem reciprocal (he : 0 ≤ ε) (hh : 2*(r+16*s) ≤ ε*α)
    (hk : back 𝒴 𝒲 j k ≠ 0) (o : Bool) :
    toll α o k ≤ (1+ε)*toll α o j := by
  have hv := compare he o ((back_live hk).2.trans hh)
  rwa [toll,toll,jac_neg] at hv

end Sill
end Moat
