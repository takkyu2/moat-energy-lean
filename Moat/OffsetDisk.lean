module

public import Moat.OffsetWidth

/-! # Decay of an off-carrier row with its other leg in a thin tube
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

def keep (α B w : ℝ) (P : Site L) : ℝ := if Far α B w P then 1 else 0
def radius (x w : ℝ) (P l : Site L) := PairLog.depth (depth x w) (𝑺+ -P) l
def wide (x w : ℝ) (P : Site L) := univ \ PairLog.disk (radius x w P) (depth x w)

omit [NeZero L] in
theorem keep_nonneg (α B w : ℝ) (P : Site L) : 0 ≤ keep α B w P := by
  unfold keep; split <;> norm_num

theorem disk_count (hL : 4 ∣ L) (h : Scale x L α B w) (hp : Far α B w P)
    (hu : depth x w ≤ t) :
    ∑ l ∈ PairLog.disk (radius x w P) t, keep α B w l ≤
      (10^50*𝑽/|Chords.s (-P).2| * (B*w))*t := by
  have hw := h.width
  have hB := h.range
  have ht := (depth_lo h).trans hu
  have hr := h.pos.trans_le (far_jac h (far_opp hp))
  have hc : height 𝑺 ≤ depth x w := (tip_height hL).le.trans (depth_pos h).le
  have hd := far_square h (far_opp hp)
  have ha : |Chords.s 𝑺.2| ≤ |Chords.s (-P).2|/4 := by
    change jac false 𝑺 ≤ _
    rw [tip_jac hL];positivity
  unfold keep
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_right_comm _ (B*w) t]
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (PairLog.strip_count
    (k:=𝑺) (l:=-P) hr (mul_pos hB hw) ht (enough_band h) (hc.trans hu)
    ((far_opp hp).2.trans ht) (hc.trans hd)
    (((far_opp hp).2.trans (depth_lo h)).trans hd) ha rfl)
  intro l hl
  obtain ⟨hm,hf⟩ := mem_filter.mp hl
  have hh := (mem_filter.mp hm).2
  exact mem_filter.mpr ⟨mem_univ _,hf.2,(le_max_right _ _).trans ((le_max_right _ _).trans hh)⟩

theorem far_sum (hL : 4 ∣ L) (h : Scale x L α B w) (hp : Far α B w P) :
    ∑ l ∈ wide x w P, keep α B w l / (radius x w P l)^2 ≤ 4*10^50*x^2*𝑽 := by
  have hv := volume_pos L
  have hx := h.pos
  have hw := h.width
  have hB := h.range
  have ht := depth_pos h
  have hr := far_jac h (far_opp hp)
  have hr' := hx.trans_le hr
  have hu : depth x w ≤ 3 := (depth_hi h).trans ((h.cap _).trans (by norm_num))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/depth x w) (by norm_num : (1:ℝ)<2)
  have hh := PairLog.decay_steps (h:=radius x w P) (keep_nonneg α B w) ht
    (show 0 ≤ (10^50*𝑽/|Chords.s (-P).2| * (B*w)) by positivity)
    (fun t hu => disk_count hL h hp hu) ((div_lt_iff₀ ht).mp hn).le
  unfold radius at hh
  rw [PairLog.disk_full hu] at hh
  have hi : (fun a b : Site L => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Site L)) := Subsingleton.elim _ _
  rw [hi] at hh
  refine hh.trans ?_
  have he := mul_le_mul (div_le_div_of_nonneg_left
    (show 0 ≤ 10^50*𝑽 by positivity) hx hr)
    (mul_le_mul_of_nonneg_right h.bound hw.le)
    (mul_nonneg hB.le hw.le) (by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 4)) ht.le).trans_eq ?_
  rw [depth]
  field_simp

end Offset
end Moat
