module

public import Moat.OffsetArea

/-! # Bounds on the mixed numerator at a finite angular cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

def mix (a b d : ℝ) := (a+b+d)^2 - (a^2+b^2)

theorem mix_bound (h : Small x) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : |d| ≤ 1/x) :
    |mix a b d| ≤ 1/x^3 := by
  have hx := h.pos
  have he := (one_le_div hx).mpr h.one
  have hh : |a+b+d| ≤ 3/x :=
    (abs_add_le ..).trans (by linarith only [abs_add_le a b,ha,hb,hd,he,show 3/x=3*(1/x) by ring])
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at ht
  have ha' : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb' : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  refine le_trans (b:=(3/x)^2+2) ?_ ?_
  · rw [mix,abs_le]
    constructor <;> linarith only [ht,ha',hb',sq_nonneg (a+b+d),sq_nonneg a,sq_nonneg b,
      sq_nonneg (3/x)]
  field_simp
  have hu : x^3 ≤ x := by simpa using h.mono (i:=1) (j:=3)
  linarith only [hu,h.size]

theorem square_diff (h : Small x) (ha : |a| ≤ 3/x) (hb : |b| ≤ 3/x) (he : |a-b| ≤ x^27) :
    |a^2-b^2| ≤ x^25 := by
  have hx := h.pos
  have hh : |a+b| ≤ 6/x :=
    (abs_add_le ..).trans (by linarith only [ha,hb,show 6/x=2*(3/x) by ring])
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul hh he (abs_nonneg _) (by positivity)).trans ?_
  rw [show 6/x*x^27 = 6*x^26 by field_simp]
  exact h.drop

theorem mix_diff {a' b' d' : ℝ} (h : Small x)
    (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) (hb' : |b'| ≤ 1)
    (hd : |d| ≤ 1/x) (hd' : |d'| ≤ 1/x)
    (he : |a-a'| ≤ x^28) (hf : |b-b'| ≤ x^28) (hg : |d-d'| ≤ x^28) :
    |mix a b d - mix a' b' d'| ≤ x^24 := by
  have hu : 1 ≤ 3/x := (one_le_div h.pos).mpr (by linarith only [h.one])
  have hi := (one_le_div h.pos).mpr h.one
  have hs {m n z : ℝ} (hm : |m| ≤ 1) (hn : |n| ≤ 1) (hz : |z| ≤ 1/x) : |m+n+z| ≤ 3/x :=
    (abs_add_le ..).trans (by linarith only [abs_add_le m n,hm,hn,hz,hi,show 3/x=3*(1/x) by ring])
  have hh : |a+b+d-(a'+b'+d')| ≤ x^27 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp hf,abs_le.mp hg,h.drop (i:=27) (j:=28) (C:=3)]
  have h₁ := square_diff h (hs ha hb hd) (hs ha' hb' hd') hh
  have h₂ := square_diff h (ha.trans hu) (ha'.trans hu) (he.trans h.mono)
  have h₃ := square_diff h (hb.trans hu) (hb'.trans hu) (hf.trans h.mono)
  rw [mix,mix,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h.drop (i:=24) (j:=25) (C:=3)]

end Offset
end Moat
