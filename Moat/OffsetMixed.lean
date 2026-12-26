module

public import Moat.OffsetNumerator
public import Moat.OffsetInterior

/-! # The local exchange and endpoint correction converge together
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

def localTerm (x α B w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  if region x α B w P j then numerator w d j P/energy w j P else 0

omit [NeZero L] in
theorem local_active (h : localTerm x α B w d j P ≠ 0) : region x α B w P j :=
  by_contra fun hh => h (ite_eq_right hh)

theorem Both.local_value (h : Both x L α B w e u D P j) (d : Momentum → ℝ) :
    sheet e w (localTerm (L:=L) x α B w d) (D,u) =
      Contour.density u.1 * (J (arc e u.1)/J (point e w u)) *
      (numerator w d j P/energy w j P) := by
  rw [sheet_value h.offset,h.value,localTerm,
    ite_eq_left (show region x α B w P j from ⟨h.support,h.retained,h.localize⟩)]

theorem Both.local_bound (h : Both x L α B w e u D P j) (hL : 4 ∣ L) (hd : Tame (1/x) d) :
    |sheet e w (localTerm (L:=L) x α B w d) (D,u) - Balance.mixedChart d e (D,u)| ≤ x^18 := by
  have hx := h.pos
  let R := J (arc e u.1)/J (point e w u)
  let Z := numerator w d j P/energy w j P
  let F := Balance.mixed D (arc e u.1) u.2 (d D)
  have hh : |(R-1)*Z| ≤ x^20 := by
    rw [abs_mul]
    refine (mul_le_mul h.ratio (h.amount hd) (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390*(1/x^4)=x^386 by field_simp]
    exact h.mono
  rw [h.local_value d,Balance.mixedChart,mul_assoc,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans ?_
  change |R*Z-F| ≤ _
  rw [show R*Z-F = (R-1)*Z+(Z-F) by ring]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add hh (h.cost_change hL hd)).trans
    (by rw [←two_mul];exact h.drop)

theorem mixed_matches (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) :
    matchesOn x α B w (localTerm (L:=L) x α B w d) (Balance.mixedChart d) := by
  rintro e ⟨D,u⟩ hz
  by_cases hh : ∃ j P, Both x L α B w e u D P j
  · obtain ⟨j,P,hP⟩ := hh
    exact Or.inl ⟨hP.window,hP.local_bound hL hd⟩
  refine Or.inr ⟨fun hi => hh (inner_both h e hz hi),?_⟩
  by_contra hn
  obtain ⟨j,P,hj,hP,hN⟩ := sheet_hit h hz (fun _ _ hn => (local_active hn).1) hn
  exact hh ⟨j,P,⟨hP,hj,(local_active hN).2.2⟩,(local_active hN).2.1⟩

theorem mixed_local (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Profile d) (ht : Tame (1/x) d) :
    |avg w (localTerm (L:=L) x α B w d)/2 - Balance.off d| ≤
      error x α B (Balance.mixedChart d)/2 := by
  have hh := Offset.compare h (fun _ _ hn => (local_active hn).1) (mixed_matches hL h ht)
    (Balance.mixed_integrable hd.test)
  rw [show Balance.off d = Offset.integral (Balance.mixedChart d) / 2 by
    unfold Balance.off Offset.integral;ring,←sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

end Offset
end Moat
