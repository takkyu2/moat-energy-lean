module

public import Moat.OffsetWidth
public import Moat.OffsetDistance

/-! # The angularly discarded sites lie in four short windows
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

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

def around (α w : ℝ) (k P : Site L) :=
  if P ∈ Track.ball k (1500*α) then Track.weight w P else 0

def fringe (α w : ℝ) (P : Site L) :=
  ∑ o : Bool, (around α w (turn o 𝑺) P + around α w (turn o (-𝑺)) P)

omit [NeZero L] in
theorem small_height (h : Scale x L α B w) : B*w ≤ α := by
  have hh : x^799 ≤ x := by simpa using h.mono (i:=1) (j:=799)
  linarith only [h.extent,hh,h.inner,h.pos]

theorem fringe_cover (hL : 4 ∣ L) (h : Scale x L α B w) (hp : height P ≤ B*w)
    (ho : jac o P < α) :
    P ∈ Track.ball (turn o 𝑺) (1500*α) ∨ P ∈ Track.ball (turn o (-𝑺)) (1500*α) := by
  have ht : Thin (B*w) 𝑺 := (tip_height hL).le.trans (mul_nonneg h.range.le h.width.le)
  have hu : Thin (B*w) (turn o P) := (turn_height o P).le.trans hp
  have hs : |Chords.s 𝑺.2| ≤ α := (tip_jac hL).le.trans h.alpha.le
  have hh := SpanPair.axis_disks hs ho.le (small_height h) ht hu
  have he (k : Site L) : gap P (turn o k) = gap (turn o P) k := by
    rw [←turn_gap o P (turn o k),show turn o (turn o k) = k by cases o <;> rfl]
  simpa only [Track.ball,mem_filter,mem_univ,true_and,he] using hh

theorem around_pos (α w : ℝ) (k P : Site L) : 0 ≤ around α w k P := by
  unfold around
  split
  · exact Track.weight_pos ..
  exact le_rfl

theorem fringe_pos (α w : ℝ) (P : Site L) : 0 ≤ fringe α w P :=
  sum_nonneg fun _ _ => add_nonneg (around_pos ..) (around_pos ..)

theorem fringe_le (hL : 4 ∣ L) (h : Scale x L α B w) (hp : height P ≤ B*w)
    (ho : jac o P < α) : Track.weight w P ≤ fringe α w P := by
  have hh := single_le_sum (f:=fun a : Bool =>
      around α w (turn a 𝑺) P + around α w (turn a (-𝑺)) P)
    (fun _ _ => add_nonneg (around_pos ..) (around_pos ..)) (mem_univ o)
  refine le_trans ?_ hh
  rcases fringe_cover hL h hp ho with ht|ht
  · refine le_trans ?_ (le_add_of_nonneg_right (around_pos ..))
    rw [around,ite_eq_left ht]
  refine le_trans ?_ (le_add_of_nonneg_left (around_pos ..))
  rw [around,ite_eq_left ht]

theorem around_sum (h : Scale x L α B w) (k : Site L) :
    ∑ P, around α w k P ≤ 6000000*α*w*𝑽 := by
  have hp := h.alpha
  have he : 1 ≤ 1500*α*L := (enough_band h).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small_height h,hp]) (Nat.cast_nonneg L))
  unfold around
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  exact (Track.weight_sum h.width (by positivity : 0 < 1500*α) (enough h) he k).trans_eq (by ring)

theorem fringe_sum (h : Scale x L α B w) :
    ∑ P : Site L, fringe α w P ≤ 24000000*α*w*𝑽 := by
  unfold fringe
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ => 6000000*α*w*𝑽 + 6000000*α*w*𝑽) ?_).trans_eq ?_
  · intro o _
    rw [sum_add_distrib]
    exact add_le_add (around_sum h (turn o 𝑺)) (around_sum h (turn o (-𝑺)))
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool]
  push_cast;ring

end Offset
end Moat
