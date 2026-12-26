module

public import Moat.RibbonGrid
public import Moat.RibbonSine

/-! # Location and height of samples in the exact coarea formula
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords Shear
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

theorem point_level (hw : 0 < w) (hu : u ∈ live e w) :
    g (point e w u) = w*u.2 := by
  have hh := normal_ordinate e.2.2 hw (show valid (chart e u.1) w u.2 from hu)
  rw [normal,div_eq_iff hw.ne',mul_comm] at hh
  exact hh

theorem point_near (h : Small x) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ live e w) (ht : |w*u.2| ≤ x^798) :
    ‖point e w u - arc e u.1‖ ≤ x^396 := by
  let X := chart e u.1
  have ha : cos X ∈ Set.Ioo (0:ℝ) 1 := by
    have h₁ : 0 < u.1^4/2 := by have := hz.1; positivity
    obtain ⟨hl,hr⟩ := cos_margin e hz
    change 0 < cos (arc e u.1).1 ∧ cos (arc e u.1).1 < 1
    exact ⟨h₁.trans_le hl,hr.trans_lt (by linarith only [h₁])⟩
  have hv : arg X w u.2 ∈ Set.Ioo (-1:ℝ) 1 := hu
  have hm := signed_recover
    (show arccos (arg X w u.2) ∈ Set.Icc (0:ℝ) π from ⟨arccos_nonneg _,arccos_le_pi _⟩)
    (show arccos (1-cos X) ∈ Set.Icc (0:ℝ) π from ⟨arccos_nonneg _,arccos_le_pi _⟩) h
    (by rw [cos_arccos hv.1.le hv.2.le,cos_arccos (by linarith only [ha.2])
      (by linarith only [ha.1]),arg,add_sub_cancel_left]; exact ht)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ ?_
  · change |(arc e u.1).1 - (arc e u.1).1| ≤ _
    simpa using pow_nonneg h.pos.le 396
  · rw [y_repr e hz]
    change |Contour.sign e.2.2 * arccos (arg X w u.2) -
      Contour.sign e.2.2 * arccos (1-cos X)| ≤ _
    rw [←mul_sub,abs_mul,abs_sign,one_mul]
    exact hm

theorem point_tiles (L : ℕ) [NeZero L] (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ live e w) : ∃ K : Site L, point e w u ∈ Tiles.tile K := by
  have h₁ : (arc e u.1).1 ∈ Set.Ico (-π) π := by
    have h := abs_le.mp (arc_mem e (Set.Ioo_subset_Icc_self hz)).1
    refine ⟨h.1,lt_of_le_of_ne h.2 ?_⟩
    intro he
    have hh := (cos_margin e hz).1
    rw [he,cos_pi] at hh
    linarith only [hh,pow_nonneg hz.1.le 4]
  have h₂ : (point e w u).2 ∈ Set.Ico (-π) π := by
    have hs : (point e w u).2 ∈ side e.2.2 := ordinate_mem e.2.2 hu
    unfold side at hs
    split at hs <;> constructor <;> linarith only [hs.1,hs.2,pi_pos]
  obtain ⟨i,hi⟩ := Atlas.cover L h₁
  obtain ⟨j,hj⟩ := Atlas.cover L h₂
  exact ⟨(i,j),hi,hj⟩

end Ribbon
end Moat
