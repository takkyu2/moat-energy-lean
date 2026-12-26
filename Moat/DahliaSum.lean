module

public import Moat.DahliaLine
public import Moat.DahliaLive

/-! # The total and tail obey the same uniform strip bound at two different widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

def zone (L : ℕ) [NeZero L] (b θ : ℝ) (o : Bool) :=
  univ.filter fun z : Site L => region b θ o z

def major (w b θ : ℝ) (z : 𝑲) :=
  (if z.1 ∈ band L (4*b) then line w z.2 else 0) +
  (if z.1 ∈ Chords.cover L 0 (4*θ) then (4:ℝ) else 0)

theorem past (hw : 0 < w) (b θ : ℝ) (z : 𝑲) : 0 ≤ major w b θ z := by
  have h := line_min hw z.2
  unfold major
  split_ifs <;> positivity

theorem inside (hw : 0 < w) (hθ : 4*θ ≤ 1/2) (hz : region b θ o z) :
    weight w z ≤ major w b θ (turn o z) := by
  rw [←weight_turn w o z,major]
  rcases hz with hh|hh
  · have hx : (turn o z).1 ∈ band L (4*b) := mem_filter.mpr ⟨mem_univ _,hh⟩
    rw [ite_eq_left hx]
    exact (close hw _).trans (le_add_of_nonneg_right (by split <;> norm_num))
  have hx : (turn o z).1 ∈ Chords.cover L 0 (4*θ) :=
    mem_filter.mpr ⟨mem_univ _,by rw [sub_zero];exact hh⟩
  rw [ite_eq_left hx]
  exact (distant (z:=turn o z) (hh.trans hθ) w).trans
    (le_add_of_nonneg_left (by split;exact (line_min hw _).le;exact le_rfl))

theorem sum_major (hw : 0 < w) (hl : 1 ≤ w*L) (hb : 0 < b) (hl' : 1 ≤ b*L)
    (θ : ℝ) :
    (∑ z : 𝑲, major w b θ z) ≤ (1024*b/w+8*(√(4*θ)+1/L))*𝑽 := by
  have hs : (∑ z : 𝑲, major w b θ z) =
      ((band L (4*b)).card:ℝ) * (∑ j : ZMod L, line w j) +
      ((Chords.cover L 0 (4*θ)).card:ℝ)*((L:ℝ)*4) := by
    rw [Fintype.sum_prod_type]
    have hx (i : ZMod L) : (∑ _ : ZMod L,
        if i ∈ Chords.cover L 0 (4*θ) then (4:ℝ) else 0) =
        if i ∈ Chords.cover L 0 (4*θ) then (L:ℝ)*4 else 0 := by
      by_cases hi : i ∈ Chords.cover L 0 (4*θ) <;> simp [hi]
    simp only [major,sum_add_distrib,hx,←ite_sum_zero]
    simp only [sum_const,nsmul_eq_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hs]
  refine (add_le_add (mul_le_mul (count (by positivity : 0 < 4*b) (by linarith only [hl']))
    (line_sum hw hl) (sum_nonneg fun _ _ => (line_min hw _).le) (by positivity))
    (mul_le_mul_of_nonneg_right (cover_size (L:=L) 0 (4*θ)) (by positivity))).trans_eq ?_
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  unfold volume
  field_simp
  ring

theorem total (hw : 0 < w) (hl : 1 ≤ w*L) (hb : 0 < b) (hl' : 1 ≤ b*L)
    (hθ : 4*θ ≤ 1/2) (o : Bool) :
    ∑ z ∈ zone L b θ o, weight w z ≤ (1024*b/w+8*(√(4*θ)+1/L))*𝑽 := by
  refine le_trans (sum_le_sum fun z hz => inside (b:=b) (o:=o) hw hθ (mem_filter.mp hz).2) ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => past hw _ _ _)).trans ?_
  have hh : (∑ z : 𝑲, major w b θ (turn o z)) = ∑ z : 𝑲, major w b θ z := by
    cases o
    · rfl
    exact Equiv.sum_comp (Side.turn L) (major w b θ)
  rw [hh]
  exact sum_major hw hl hb hl' _

end Dahlia
end Moat
